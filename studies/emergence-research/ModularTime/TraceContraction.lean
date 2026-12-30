import ModularTime.ChiralFrame
import Mathlib.Analysis.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace ModularTime.Comparison.Defect
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev M (I : Type*) := Matrix I I ℂ
variable {L A V U X : M I} {d : ℝ}

theorem gram (X : M I) : ‖X‖^2 = (X * Xᴴ).trace.re := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re]
  simp only [Real.rpow_two]

theorem trace_identity (step : L*Lᴴ = 1-V*Vᴴ) (A : M I) :
    ‖A*L‖^2 + ‖A*V‖^2 = ‖A‖^2 := by
  rw [gram,gram (A*V),gram A,conjTranspose_mul,conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc L,step,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,trace_sub,Complex.sub_re]
  simp only [Matrix.mul_assoc]
  ring

theorem conserve (step : L*Lᴴ = 1-V*Vᴴ) (X : M I) :
    ‖Lᴴ*X‖^2 + ‖Vᴴ*X‖^2 = ‖X‖^2 := by
  have y := trace_identity step Xᴴ
  rw [← frobenius_norm_conjTranspose (Xᴴ * L),
    ← frobenius_norm_conjTranspose (Xᴴ * V),conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,frobenius_norm_conjTranspose] at y
  exact y

theorem powers (step : L*Lᴴ = 1-V*Vᴴ) (j : ℕ) :
    ‖1-V^j‖ ≤ j*‖1-V‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show 1-V^j*V=(1-V)+(1-V^j)*V by
      rw [Matrix.sub_mul,Matrix.one_mul];abel]
    have a := trace_identity step (1-V^j)
    have z : ‖(1-V^j)*V‖ ≤ ‖1-V^j‖ := by
      nlinarith [norm_nonneg ((1-V^j)*V),norm_nonneg (1-V^j),sq_nonneg ‖(1-V^j)*L‖]
    rw [Nat.cast_succ]
    exact (norm_add_le _ _).trans (by linarith)

/-- A is a square root factor of the positive weight.
Here d is the square root of the error in its quadratic inequality. -/
def defect (A V : M I) (d : ℝ) :=
  ∀ X : M I, ‖A*X‖^2 - ‖A*V*X‖^2 ≤ d^2*‖X‖^2

theorem commute_bound (step : L*Lᴴ = 1-V*Vᴴ) (h : defect A V d)
    (z : 0 ≤ d) (j : ℕ) :
    ‖A*(1-V^j)*L‖ ≤ j*d*‖1-V‖ := by
  have c : Commute (1-V^j) V := (Commute.one_left V).sub_left
    ((Commute.refl V).pow_left j)
  have eq : A*(1-V^j)*V = A*V*(1-V^j) := by
    rw [Matrix.mul_assoc,c.eq,Matrix.mul_assoc]
  have t := trace_identity step (A*(1-V^j))
  rw [eq] at t
  have m : ‖A*(1-V^j)*L‖ ≤ d*‖1-V^j‖ := by
    nlinarith [h (1-V^j),norm_nonneg (A*(1-V^j)*L),
      mul_nonneg z (norm_nonneg (1-V^j))]
  exact m.trans ((mul_le_mul_of_nonneg_left (powers step j) z).trans_eq (by ring))

end ModularTime.Comparison.Defect
end
