import ClockFlow.Tree

/-! A test for a single line of changes. Pairwise overlap of the
observable influence sets is sufficient as well as necessary. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V : Type*} {D : P → Finset V} {u v : V} {l t : List P}

def Overlap (D : P → Finset V) := ∀ i j, i ≠ j → ∃ v, v ∈ D i ∧ v ∈ D j

def Timeline (D : P → Finset V) (t : List P) :=
  (∀ i, i ∈ t) ∧ ∀ l, (∃ v, Word D v l) ↔ l <+: t

theorem Word.same (h : Word D u l) (k : Word D v t) (a : l ⊆ t) (b : t ⊆ l) : l = t :=
  h.unique ⟨fun i => ⟨fun p => (h.covers i).mp (b p),fun p => a ((h.covers i).mpr p)⟩,k.orders⟩

theorem Timeline.unique (h : Timeline D l) (k : Timeline D t) : l = t := by
  obtain ⟨_,p⟩ := (h.2 _).mpr List.prefix_rfl
  obtain ⟨_,q⟩ := (k.2 _).mpr List.prefix_rfl
  exact p.same q (fun i _ => k.1 i) (fun i _ => h.1 i)

theorem Timeline.overlap (h : Timeline D t) : Overlap D := by
  obtain ⟨v,p⟩ := (h.2 _).mpr List.prefix_rfl
  exact fun i j _ => ⟨v,(p.covers i).mp (h.1 i),(p.covers j).mp (h.1 j)⟩

variable [DecidableEq V] {L : Law V} {E : P → Bond V} {o : V}

theorem Word.prefix (p : Word D u l) (q : Word D v t) (h : Family L E o D) (a : l ⊆ t) :
    l <+: t := by
  induction t using List.reverseRecOn generalizing v with
  | nil =>
    have z : l = [] := by
      cases l with
      | nil => rfl
      | cons i t => exact False.elim ((List.not_mem_nil) (a (List.mem_cons_self ..)))
    rw [z]
  | append_singleton t i ih =>
    by_cases ii : i ∈ l
    · have b : t ++ [i] ⊆ l := by
        intro j m
        rcases List.mem_append.mp m with m|m
        · have b := (List.pairwise_append.mp q.orders).2.2 j m i (by simp)
          exact (p.covers _).mpr (b.1 ((p.covers _).mp ii))
        rw [List.mem_singleton.mp m]
        exact ii
      rw [p.same q a b]
    have ss : l ⊆ t := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [ne] using a hj
    exact (ih (q.pop h) ss).trans (List.prefix_append _ _)

theorem prefix_realized (h : Family L E o D) (q : Word D v t) (p : l <+: t) :
    ∃ u, Word D u l := by
  obtain ⟨s,rfl⟩ := p
  induction s using List.reverseRecOn generalizing v with
  | nil => exact ⟨v,by simpa using q⟩
  | append_singleton s i ih =>
    rw [← List.append_assoc] at q
    exact ih (q.pop h)

variable [Fintype P]

theorem Family.timeline (h : Family L E o D) :
    Overlap D ↔ ∃! t, Timeline D t := by
  constructor
  · intro p
    have hit : ∃ v, ∀ i, v ∈ D i := by
      rcases (univ : Finset P).eq_empty_or_nonempty with a|ne
      · exact ⟨o,fun i => False.elim (by have := mem_univ i; rw [a] at this; exact notMem_empty _ this)⟩
      obtain ⟨i,_,least⟩ := univ.exists_min_image (fun i => (D i).card) ne
      refine ⟨(E i).b,fun j => ?_⟩
      by_cases ij : i=j
      · subst j; exact h.head i
      have s := (h.overlap ij).mp (p i j ij)
      exact (s.resolve_right (fun k => (least j (mem_univ _)).not_gt (card_lt_card k))).1 (h.head i)
    obtain ⟨v,all⟩ := hit
    obtain ⟨t,q⟩ := h.word v
    have z : ∀ i, i ∈ t := fun i => (q.covers i).mpr (all i)
    have m : Timeline D t := by
      refine ⟨z,fun l => ⟨?_,prefix_realized h q⟩⟩
      rintro ⟨u,w⟩
      exact w.prefix q h (fun i _ => z i)
    exact ⟨t,m,fun _ other => other.unique m⟩
  rintro ⟨_,w,_⟩
  exact w.overlap

omit [Fintype P] in
theorem Family.same_place (h : Family L E o D) (all : Function.Surjective (endpoints o E))
    (p : Word D u l) (q : Word D v l) : u = v := by
  have step (w : V) (i : P) (t : List P) (p : Word D w (t ++ [i])) : w = (E i).b := by
    have iin := (p.covers i).mp (by simp)
    obtain ⟨j,rfl⟩ := all w
    cases j with
    | none => exact False.elim (h.off i iin)
    | some j =>
      by_cases a : j=i
      · rw [a]; rfl
      have ancestor := h.parent.mp ((h.other a).mpr iin)
      have jmem : j ∈ t := by simpa [a] using (p.covers j).mpr (h.head j)
      have below := (List.pairwise_append.mp p.orders).2.2 j jmem i (by simp)
      exact False.elim (ancestor.2 below.1)
  cases l using List.reverseRecOn with
  | nil =>
    have root (w : V) (t : Word D w []) : w = o := by
      obtain ⟨j,rfl⟩ := all w
      cases j with
      | none => rfl
      | some i => exact False.elim (List.not_mem_nil ((t.covers i).mpr (h.head i)))
    exact (root _ p).trans (root _ q).symm
  | append_singleton l i => exact (step _ i l p).trans (step _ i l q).symm

end ClockFlow.Bonds
