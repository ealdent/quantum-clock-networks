import ClockFlow.Rooted

/-! What is recovered from the scalar challenges is a hierarchy of
disjoint or nested sets, including a path word for each position. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V : Type*} [DecidableEq V] {L : Law V} {E : P → Bond V} {o v : V}
    {D : P → Finset V} {i j : P} {l t : List P}

theorem Family.tail (h : Family L E o D) (i : P) : (E i).a ∉ D i := by
  have u := (h.cut i).start
  simpa [lamp] using u

theorem Family.head (h : Family L E o D) (i : P) : (E i).b ∈ D i := by
  have u := (h.cut i).finish
  simpa [lamp] using u

theorem Family.other (h : Family L E o D) (ne : i ≠ j) :
    (E i).a ∈ D j ↔ (E i).b ∈ D j :=
  lamp_eq.mp (h.joint i j ne).2.1

theorem Family.sides (h : Family L E o D) (ne : i ≠ j) (v : V) :
    (v ∈ D i ↔ (E j).a ∈ D i) ∨ (v ∈ D j ↔ (E i).a ∈ D j) :=
  ((h.joint i j ne).2.2 v).imp lamp_eq.mp lamp_eq.mp

theorem Family.parent (h : Family L E o D) :
    (E i).a ∈ D j ↔ D i ⊂ D j := by
  constructor
  · intro mem
    have ne : i ≠ j := by rintro rfl; exact h.tail _ mem
    have no : (E j).a ∉ D i := by
      rcases h.sides ne o with p|p
      · exact fun f => h.off _ (p.mpr f)
      exact False.elim (h.off _ (p.mpr mem))
    refine ⟨?_,fun k => h.tail i (k mem)⟩
    intro v hv
    exact ((h.sides ne v).resolve_left (fun e => no (e.mp hv))).mpr mem
  · intro k
    have ne : i ≠ j := by rintro rfl; exact k.2 (Subset.refl _)
    exact (h.other ne).mpr (k.1 (h.head i))

theorem Family.common (h : Family L E o D) (ne : i ≠ j) (a : v ∈ D i) (b : v ∈ D j) :
    D i ⊂ D j ∨ D j ⊂ D i := by
  rcases h.sides ne v with p|p
  · exact Or.inr (h.parent.mp (p.mp a))
  exact Or.inl (h.parent.mp (p.mp b))

theorem Family.overlap (h : Family L E o D) (ne : i ≠ j) :
    (∃ v, v ∈ D i ∧ v ∈ D j) ↔ D i ⊂ D j ∨ D j ⊂ D i := by
  constructor
  · rintro ⟨_,x,y⟩
    exact h.common ne x y
  rintro (p|p)
  · exact ⟨_,h.head i,p.1 (h.head i)⟩
  exact ⟨_,p.1 (h.head j),h.head j⟩

theorem Family.inj (h : Family L E o D) : Function.Injective (fun i => (E i).b) := by
  intro i j e
  by_contra ne
  change (E i).b = (E j).b at e
  have hj : (E i).b ∈ D j := e.symm ▸ h.head j
  have hi : (E j).b ∈ D i := e ▸ h.head i
  exact (h.parent.mp ((h.other ne).mpr hj)).2 (h.parent.mp ((h.other (Ne.symm ne)).mpr hi)).1

structure Word (D : P → Finset V) (v : V) (l : List P) : Prop where
  covers : ∀ i, i ∈ l ↔ v ∈ D i
  orders : l.Pairwise (fun i j => D j ⊂ D i)

omit [DecidableEq V] in
theorem Word.nd (w : Word D v l) : l.Nodup :=
  w.orders.imp fun h e => h.2 (by rw [e])

omit [DecidableEq V] in
theorem Word.unique (w : Word D v l) (u : Word D v t) : l = t := by
  let rel := fun i j => D j ⊂ D i
  letI : IsAntisymm P rel := ⟨fun _ _ a b => False.elim (a.2 b.1)⟩
  exact List.eq_of_perm_of_sorted (r := rel)
    ((List.perm_ext_iff_of_nodup w.nd u.nd).mpr fun i => (w.covers i).trans (u.covers i).symm)
    w.orders u.orders

theorem Word.finish (w : Word D (E i).a l) (h : Family L E o D) :
    Word D (E i).b (l ++ [i]) := by
  constructor
  · intro j
    by_cases a : i=j
    · subst j; simp [h.head]
    simp [w.covers,h.other a,Ne.symm a]
  apply List.pairwise_append.mpr
  refine ⟨w.orders,by simp,?_⟩
  intro j hj k hk
  rw [List.mem_singleton.mp hk]
  exact h.parent.mp ((w.covers j).mp hj)

theorem Word.pop (w : Word D v (l ++ [i])) (h : Family L E o D) :
    Word D (E i).a l := by
  obtain ⟨p,_,q⟩ := List.pairwise_append.mp w.orders
  refine ⟨fun j => ?_,p⟩
  constructor
  · intro hj
    exact h.parent.mpr (q j hj i (by simp))
  intro a
  have b : v ∈ D i := (w.covers i).mp (by simp)
  have e := (w.covers j).mpr ((h.parent.mp a).1 b)
  have ne : j ≠ i := by rintro rfl; exact h.tail _ a
  simpa [ne] using e

theorem Family.word [Fintype P] (h : Family L E o D) (v : V) : ∃ l, Word D v l := by
  classical
  suffices ∀ s : Finset P, (∀ i ∈ s, v ∈ D i) →
      ∃ l : List P, (∀ i, i ∈ l ↔ i ∈ s) ∧ l.Pairwise (fun i j => D j ⊂ D i) by
    obtain ⟨l,a,b⟩ := this (univ.filter fun i => v ∈ D i) fun _ hi => (mem_filter.mp hi).2
    exact ⟨l,fun i => by simp [a],b⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro all
    rcases s.eq_empty_or_nonempty with a|ne
    · exact ⟨[],by simp [a]⟩
    obtain ⟨i,hi,max⟩ := s.exists_max_image (fun i => (D i).card) ne
    obtain ⟨l,mem,p⟩ := ih (s.erase i) (erase_ssubset hi) fun j hj => all j (mem_of_mem_erase hj)
    refine ⟨i::l,fun j => ?_,List.pairwise_cons.mpr ⟨?_,p⟩⟩
    · by_cases ji : j=i
      · subst j; simp [hi]
      simp [mem,ji]
    intro j hj
    obtain ⟨ji,js⟩ := mem_erase.mp ((mem j).mp hj)
    exact (h.common ji (all j js) (all i hi)).resolve_right
      fun bad => (max j js).not_gt (card_lt_card bad)

end ClockFlow.Bonds
