import ClockFlow.PhaseControlled
import ClockFlow.PairedSigns

/-! Each positive component lives on the occupied space. Anticommutation there is sufficient. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

theorem contained (w : ∀ d, 0≤W d) (t : ∑ d, W d=R) (h : X*R=0) (d : D) :
    X*W d=0 := by
  have e : 0≤Xᴴ*X := (posSemidef_conjTranspose_mul_self _).nonneg
  have v : ∑ d, dot (W d) (Xᴴ*X)=0 := by
    rw [dot_sum,t,dot_symm,dot,Matrix.mul_assoc,h,Matrix.mul_zero,trace_zero,Complex.zero_re]
  have a := (sum_eq_zero_iff_of_nonneg (fun j _ => Recall.positive_dot (w j) e)).mp v d (mem_univ d)
  have x := Recall.dot_zero (w d) e a
  rw [← Tag.weight_zero,Tag.weight,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X,x,Matrix.mul_zero,trace_zero,Complex.zero_re]

def directions (F : G → Operator I) (R : Operator I) :=
  (∀ i, Symmetry (F i)) ∧ ∀ i j, i≠j → (F i*F j+F j*F i)*R=0

omit [Fintype G] in
theorem inside (h : directions F R) (w : ∀ d, 0≤W d) (t : ∑ d, W d=R) (d : D) :
    directions F (W d) :=
  ⟨h.1,fun i j n => contained w t (h.2 i j n) d⟩

end ClockFlow.PhaseDisk
