import ModularTime.LagDevice

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

theorem expression (t : ℝ) :
    A.reward t = A.joint t true true - 2*target t*(⟪A.v,A.U t A.v⟫_ℂ).re +
       target t ^ 2 * A.p := by
  have k := A.difference t
  rw [diff,A.minus] at k
  rw [reward,A.minus]
  linear_combination target t * k

theorem reward_norm (t : ℝ) : A.reward t = ‖A.residual t‖^2 := by
  rw [A.expression,A.plus,residual,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,inner_smul_right,
    ← inner_conj_symm _ A.v, A.cross,norm_smul,Complex.norm_real,Real.norm_eq_abs,p,mul_pow,sq_abs]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re]
  ring

theorem reward_cont : Continuous A.reward := by
  simp_rw [show A.reward = fun t => ‖A.residual t‖^2 from funext (A.reward_norm)]
  unfold residual target
  have h := A.path A.v
  fun_prop

theorem sees_im (t : ℝ) :
    (⟪A.v,A.residual t⟫_ℂ).im = (⟪A.v,A.U t A.v⟫_ℂ).im := by
  rw [residual,inner_sub_right,inner_smul_right,A.cross,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

theorem inequality (t : ℝ) : (⟪A.v,A.U t A.v⟫_ℂ).im ^ 2 ≤ A.p * A.reward t := by
  have k := (Complex.abs_im_le_norm ⟪A.v,A.residual t⟫_ℂ).trans
    (norm_inner_le_norm A.v (A.residual t))
  have h := pow_le_pow_left₀ (abs_nonneg _) k 2
  rwa [A.sees_im,sq_abs,mul_pow,← A.reward_norm] at h

variable {A}

omit [IsFiniteMeasure μ] in
theorem Spectral.total (h : A.Spectral μ) : μ.real univ = A.p * (1-A.p) := by
  have u := h.re 0
  rw [A.origin,← RCLike.re_to_complex,inner_self_eq_norm_sq,even] at u
  simp only [mul_zero,cos_zero,integral_const,smul_eq_mul,mul_one] at u
  unfold p at u ⊢
  linarith

omit [IsFiniteMeasure μ] in
theorem Spectral.data (h : A.Spectral μ) : Data μ A.p A.diff A.reward where
  prob := sq_nonneg _
  mass := h.total
  mismatch t := by rw [A.difference,h.re]
  cont := A.reward_cont
  pos t := by rw [A.reward_norm]; exact sq_nonneg _
  bound t := by rw [← h.im]; exact A.inequality _

end Device

end ModularTime.SpectrumTest

