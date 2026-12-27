import Formal.ClockNetwork

/-!
The entire transition graph is defined by local changes, with an optional
mask D specifying which clocks retain their coherent hopping term. Each
label is a partial matching. Two possible last activations must commute.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

def Move (f : Policy G B) (i : V) (x y : Word G B) : Prop :=
  ready x i ∧ write f x i = y

def Flip (f : Policy G B) (i : V) (x y : Word G B) : Prop :=
  Move f i x y ∨ Move f i y x

def Neighbours (f : Policy G B) (D : Finset V) (x y : Word G B) : Prop :=
  ∃ i ∈ D, Flip f i x y

/-- A configuration that admits no deletion in this mask. -/
def Root (f : Policy G B) (D : Finset V) (q : Word G B) : Prop :=
  ∀ i ∈ D, ∀ x, ¬ Move f i x q

inductive Grow (f : Policy G B) (D : Finset V) (q : Word G B) : Word G B → Prop
  | start : Grow f D q q
  | add {x : Word G B} {i : V} (p : Grow f D q x) (hi : i ∈ D)
      (a : ready x i) : Grow f D q (write f x i)

variable {f : Policy G B} {D : Finset V} {q x y z : Word G B} {i j : V}

theorem Move.on (m : Move f i x y) : y i ≠ none := by rw [← m.2]; exact written f x i

theorem Move.restore (m : Move f i x y) : clear y i = x := by
  rw [← m.2]; exact clear_write _ m.1.1

theorem Move.elsewhere (m : Move f i x y) (h : j ≠ i) : y j = x j := by
  rw [← m.2, write_ne _ _ h]

theorem Move.unseen (m : Move f i x y) (j : V) : slot y j i = none := by
  rw [← m.2]; exact write_unseen f m.1 j

theorem Flip.symm (h : Flip f i x y) : Flip f i y x := Or.symm h

theorem Flip.elsewhere (h : Flip f i x y) (n : j ≠ i) : y j = x j :=
  h.elim (fun m => m.elsewhere n) (fun m => (m.elsewhere n).symm)

theorem Flip.different (h : Flip f i x y) : x i ≠ y i := by
  intro e
  rcases h with m | m
  · exact m.on (e.symm.trans m.1.1)
  · exact m.on (e.trans m.1.1)

theorem Flip.unique (h : Flip f i x y) (k : Flip f i x z) : y = z := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.2.symm.trans k.2
  · exact (k.on h.1.1).elim
  · exact (h.on k.1.1).elim
  · exact h.restore.symm.trans k.restore

theorem Flip.label (h : Flip f i x y) (k : Flip f j x y) : i = j := by
  by_contra n
  exact h.different (k.elsewhere n).symm

theorem Neighbours.symm (h : Neighbours f D x y) : Neighbours f D y x := by
  obtain ⟨k,hk,m⟩ := h
  exact ⟨k,hk,m.symm⟩

theorem root_blank (f : Policy G B) (D : Finset V) : Root f D (blank G B) :=
  fun _ _ _ h => h.on rfl

theorem Grow.step (p : Grow f D q x) (hi : i ∈ D) (m : Move f i x y) :
    Grow f D q y := m.2 ▸ p.add hi m.1

theorem Grow.mono {E : Finset V} (sub : D ⊆ E) (p : Grow f D q x) : Grow f E q x := by
  induction p with
  | start => exact .start
  | add _ h a ih => exact ih.add (sub h) a

theorem Grow.trans (p : Grow f D q x) (r : Grow f D x y) : Grow f D q y := by
  induction r with
  | start => exact p
  | add _ h a ih => exact ih.add h a

theorem Grow.fixes (p : Grow f D q x) (h : q i ≠ none) : x i = q i := by
  induction p with
  | start => rfl
  | @add y j _ _ a ih =>
    have e : i ≠ j := by rintro rfl; exact h (ih.symm.trans a.1)
    rw [write_ne _ _ e,ih]

theorem Grow.outside (p : Grow f D q x) (h : i ∉ D) : x i = q i := by
  induction p with
  | start => rfl
  | @add y j _ hj _ ih =>
    have e : i ≠ j := by rintro rfl; contradiction
    rw [write_ne _ _ e,ih]

theorem Grow.ready_base (p : Grow f D q x) (a : ready x i) : ready q i := by
  induction p with
  | start => exact a
  | add _ _ b ih => exact ih ((ready_write f b i).mp a).2

theorem Move.independent (a : Move f i x z) (b : Move f j y z) (n : i ≠ j) :
    ¬G.Adj i j := by
  intro edge
  have saw := (sees_write f x i j).mpr ⟨edge,by rw [← a.elsewhere n.symm]; exact b.on⟩
  rw [a.2] at saw
  exact saw (b.unseen i)

theorem Move.square (a : Move f i x z) (b : Move f j y z) (n : i ≠ j) :
    ∃ w, Move f j w x ∧ Move f i w y := by
  have edge := a.independent b n
  let w := clear x j
  have ix : x i = none := a.1.1
  have wj : w j = none := clear_self ..
  have wi : w i = none := (clear_ne _ n).trans ix
  have l : listen w j = listen y j := by
    apply listen_congr
    intro k hk
    have ki : k ≠ i := by rintro rfl; exact edge hk.symm
    rw [show w k = x k from clear_ne x hk.ne.symm, ← a.elsewhere ki,b.elsewhere hk.ne.symm]
  have l' : listen w i = listen x i :=
    listen_congr fun k hk => clear_ne _ (by rintro rfl; contradiction)
  have aw : ready w i := by
    refine ⟨wi,fun k => ?_⟩
    by_cases h : k = j
    · subst k; exact slot_none wj _
    rw [slot_congr (show w k = x k from clear_ne x h),a.1.2]
  have bw : ready w j := by
    refine ⟨wj,fun k => ?_⟩
    by_cases h : k = j
    · subst k; exact slot_none wj _
    by_cases e : k = i
    · subst k; exact slot_none wi _
    have wx : w k = z k := (clear_ne x h).trans (a.elsewhere e).symm
    rw [slot_congr wx,b.unseen]
  refine ⟨w,⟨bw,?_⟩,aw,?_⟩
  · funext k
    by_cases h : k = j
    · subst k
      rw [← a.elsewhere n.symm,← b.2,write_self,write_self,l]
    rw [write_ne _ _ h]; exact clear_ne _ h
  · funext k
    by_cases h : k = i
    · subst k
      rw [← b.elsewhere n,← a.2,write_self,write_self,l']
    by_cases e : k = j
    · subst k; rw [write_ne _ _ n.symm,wj,b.1.1]
    rw [write_ne _ _ h,← b.elsewhere e,a.elsewhere h]; exact clear_ne _ e

/-- The cone of upward moves from a terminal deletion is closed under
downward moves as well. No assumption of monotone paths is required. -/
theorem Grow.back (base : Root f D q) (p : Grow f D q x)
    (hi : i ∈ D) (m : Move f i y x) : Grow f D q y := by
  induction p generalizing i y with
  | start => exact (base i hi y m).elim
  | @add t j r hj a ih =>
    have b : Move f j t (write f t j) := ⟨a,rfl⟩
    by_cases n : i = j
    · subst j; rw [← m.restore,b.restore]; exact r
    obtain ⟨w,wy,wt⟩ := m.square b n
    exact (ih hi wt).step hj wy

theorem Grow.closed (base : Root f D q) (p : Grow f D q x) (h : Neighbours f D x y) :
    Grow f D q y := by
  obtain ⟨k,hk,a|a⟩ := h
  · exact p.step hk a
  · exact p.back base hk a

theorem Grow.same_root (rx : Root f D x) (ry : Root f D y)
    (p : Grow f D x z) (r : Grow f D y z) : x = y := by
  induction p with
  | start =>
    have direct : ∀ {u}, Grow f D y u → Root f D u → u = y := by
      intro u l m
      cases l with
      | start => rfl
      | @add t i _ h a => exact (m i h t ⟨a,rfl⟩).elim
    exact direct r rx
  | add _ h a ih => exact ih (r.back ry h ⟨a,rfl⟩)

end ClockNetwork
