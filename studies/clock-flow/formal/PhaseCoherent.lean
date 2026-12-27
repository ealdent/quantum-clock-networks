import ClockFlow.PhaseFamily

/-! The simultaneous construction also reproduces the matrix coherences across all commands and answers. -/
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

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem between (r : R.IsHermitian) (K T : L → Operator I) (i j : L)
    {y : ℂ} (u : U*R=z • R) (v : V*R=y • R) :
    (K i*U)*R*(T j*V)ᴴ=(z • K i)*R*(y • T j)ᴴ := by
  have e := congrArg Matrix.conjTranspose v
  rw [conjTranspose_mul,conjTranspose_smul,r.eq] at e
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (K i*U),e,
    Matrix.mul_smul,Matrix.mul_assoc (K i),u,Matrix.mul_smul,conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

variable [Fintype D] {W : D → Operator I}

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem all_blocks (w : ∀ d, 0≤W d) (a : ∑ d, W d=R) {φ : G → D → ℂ}
    (f : ∀ i d, F i*W d=φ i d • W d) (B : G → L → Operator I)
    (i j : G) (l m : L) :
    (B i l * F i)*R*(B j m * F j)ᴴ =
      ∑ d, (φ i d • B i l)*W d*(φ j d • B j m)ᴴ := by
  rw [← a,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun d _ => between (nonneg_iff_posSemidef.mp (w d)).isHermitian
    (B i) (B j) l m (f i d) (f j d)

end ClockFlow.PhaseLaw
