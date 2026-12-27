import ClockFlow.PhasePieces

/-! A finite family can be refined simultaneously with no assumption on unoccupied states. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}
variable {G : Type*} {F : G → Operator I} {s : Finset G}

theorem insert_one [DecidableEq G] (u : ∀ i, F i ∈ unitary (Operator I)) (c : compatible F R)
    (j : G) (h : ∀ d, splits s F (part (F j) R d)) :
    splits (insert j s) F R := by
  unfold splits at h
  choose Y m W p using h
  letI : ∀ d, Fintype (Y d) := m
  refine ⟨Σ d, Y d,inferInstance,fun v => W v.1 v.2,?_,?_,?_,?_,?_⟩
  · exact fun v => (p v.1).pos v.2
  · rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun d _ => (p d).add).trans (total (u j) R)
  · exact fun B b v => (p v.1).support B (restrict (u j) (c.1 j) v.1 b) v.2
  · intro A a k v
    exact (p v.1).preserve A (charge (u j) a (k j (mem_insert_self _ _)) v.1)
      (fun i y => k i (mem_insert_of_mem y)) v.2
  intro i l v
  rcases mem_insert.mp l with e|y
  · subst i
    exact ⟨v.1.val,modulus (u j) v.1,
      inherited (fun B b => (p v.1).support B b v.2) (eigen_part (u j) R v.1)⟩
  exact (p v.1).known i y v.2

theorem simultaneous (s : Finset G) (u : ∀ i, F i ∈ unitary (Operator I))
    (r : 0≤R) (c : compatible F R) : splits s F R := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => exact empty F r
  | @insert j s _ ih =>
    exact insert_one u c j fun d =>
      ih (part_positive (u j) r (c.1 j) d) (smaller u c j d)

end ClockFlow.PhaseLaw
