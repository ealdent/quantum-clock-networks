import ClockFlow.PhasePieces

/-! A common source label enforcing scalar action forces commutation on the occupied part. -/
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

variable [Fintype D] {W : D → Operator I}

omit [DecidableEq I] in
theorem exchange (h : scalarOn A X) (k : scalarOn U X) :
    A*U*X=U*A*X := by
  obtain ⟨a,_,e⟩ := h
  obtain ⟨b,_,f⟩ := k
  rw [Matrix.mul_assoc,Matrix.mul_assoc,f,e,Matrix.mul_smul,Matrix.mul_smul,e,f,
    smul_smul,smul_smul,mul_comm b a]

theorem required (u : ∀ i, F i ∈ unitary (Operator I)) (w : ∀ d, 0≤W d)
    (t : ∑ d, W d=R) (k : ∀ i d, scalarOn (F i) (W d)) : compatible F R := by
  rw [← t]
  constructor
  · intro i
    apply Commute.sum_right
    intro d _
    obtain ⟨z,a,e⟩ := k i d
    exact fixed (u i) (w d) e a
  intro i j
  rw [Matrix.mul_sum,Matrix.mul_sum]
  exact sum_congr rfl fun d _ => exchange (k i d) (k j d)

end ClockFlow.PhaseLaw
