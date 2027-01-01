import ConeObservationDual
import ConeObservationGlobal

/-! # A dual bound for the polarized charge on the initial slice -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

def factor (κ : ℝ) : ℝ := 1 + 2 * ‖Complex.I * (κ:ℂ) - 1/2‖^2

theorem factor_pos (κ : ℝ) : 0 < factor κ := by unfold factor; positivity

variable {κ v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

private theorem weighted_sq {q : ℝ} (hq : 1/2 ≤ q) (u y k : ℝ) :
    (u+k*y)^2 ≤ (1+2*k^2) * (u^2 + q*y^2) := by
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (sq_nonneg y))
    (show 0 ≤ 1+2*k^2 by positivity)
  nlinarith only [e, sq_nonneg (2*k*u-y)]

private theorem pointwise (hu : Regular U) (hi : Initial κ f) (g : Field) (v x : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    2*d * ‖density f g (0,x)‖ ≤ d^2 * ‖f (0,x)‖^2 + factor κ * level v U g (0,x) := by
  let k := ‖Complex.I * (κ:ℂ) - 1/2‖
  have hq := hu.lower (0,x)
  have h1 : ‖density f g (0,x)‖ ≤ ‖f (0,x)‖ * (‖dt g (0,x)‖ + k * ‖g (0,x)‖) := by
    unfold density
    rw [hi x]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, norm_star, norm_star, norm_mul]
    unfold k
    exact le_of_eq (by ring)
  have h₂ : (‖dt g (0,x)‖ + k * ‖g (0,x)‖)^2 ≤ factor κ * level v U g (0,x) := by
    apply (weighted_sq hq _ _ _).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (le_add_of_nonneg_right (mul_nonneg (sq_nonneg v)
        (sq_nonneg ‖dx g (0,x)‖))) _) (factor_pos κ).le
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*d)).trans
  nlinarith only [h₂, sq_nonneg (d*‖f (0,x)‖ - (‖dt g (0,x)‖ + k * ‖g (0,x)‖))]

theorem square_integrable (hf : Solves v U f) (t : ℝ) :
    Integrable (fun x : ℝ => ‖f (t,x)‖^2) := by
  have hc : Continuous (fun x : ℝ => f (t,x)) :=
    hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  apply (hc.norm.pow 2).integrable_of_hasCompactSupport
  obtain ⟨A,hA⟩ := hf.support |t|
  apply HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A))
  intro x hx
  have h := hA t x le_rfl (lt_of_not_ge fun h => hx (abs_le.mp h))
  simp [h]

theorem charge_bound (hu : Regular U) (hf : Solves v U f) (hi : Initial κ f)
    (hg : Solves v U g) {d : ℝ} (hd : 0 ≤ d) :
    2*d * ‖charge f g 0‖ ≤ d^2 * (∫ x : ℝ, ‖f (0,x)‖^2) + factor κ * energy v U g 0 := by
  have h₁ := (square_integrable hf 0).const_mul (d^2)
  have h₂ := (level_integrable hu hg 0).const_mul (factor κ)
  have hpos : 0 ≤ 2*d := by positivity
  have e : 2*d * ‖charge f g 0‖ =
      ‖∫ x : ℝ, ((2*d:ℝ):ℂ) * density f g (0,x)‖ := by
    rw [charge, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [e, energy, ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  apply norm_integral_le_of_norm_le (h₁.add h₂)
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact pointwise hu hi g v x hd

#print axioms factor_pos
#print axioms square_integrable
#print axioms charge_bound
end ADM.Cone.KG.Observe
