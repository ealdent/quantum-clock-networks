import TorusChargeTightRadial

/-! # A uniform finite-radius comparison of occupation and Husimi tails -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Charge

/-- Root mean square radius of one mode in the conditional Husimi law. -/
def radius (h : ℝ) (i : AllMode) (μ : AllOcc) : ℝ :=
  Real.sqrt (h * ((μ.count i : ℝ) + 1))

/-- An annulus miss in the scaled radial variable. -/
def miss (h : ℝ) (i : AllMode) (a r : ℝ) (z : Labels) : ℝ :=
  if r ≤ |Real.sqrt h * ‖z i‖ - a| then 1 else 0

theorem miss_measurable (h : ℝ) (i : AllMode) (a r : ℝ) :
    Measurable (miss h i a r) :=
  Measurable.ite (measurableSet_le measurable_const
    ((((measurable_pi_apply i).norm.const_mul _).sub measurable_const).abs))
    measurable_const measurable_const

theorem miss_bound (h : ℝ) (i : AllMode) (a r : ℝ) (z : Labels) :
    |miss h i a r z| ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem miss_nonneg (h : ℝ) (i : AllMode) (a r : ℝ) (z : Labels) :
    0 ≤ miss h i a r z := by
  unfold miss
  split <;> norm_num

theorem miss_invariant (h : ℝ) (i : AllMode) (a r : ℝ) (w : AllMode → ℝ) :
    Invariant w (miss h i a r) := by
  intro t z
  simp only [miss,turn,norm_mul,Bargmann.phase_norm,one_mul]

private theorem root_bound {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    (x - Real.sqrt m)^2 ≤ (x^2 - m)^2 / m := by
  rw [le_div_iff₀ hm]
  have hs := Real.sq_sqrt hm.le
  calc
    _ ≤ (x - Real.sqrt m)^2 * (x + Real.sqrt m)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg m]) (sq_nonneg _)
    _ = _ := by rw [← mul_pow,mul_comm (x - _),← sq_sub_sq,hs]

theorem radius_noise {h : ℝ} (hh : 0 ≤ h) (i : AllMode) (μ : AllOcc) (z : Labels) :
    (Real.sqrt h * ‖z i‖ - radius h i μ)^2 ≤ h * noise i μ z := by
  rw [radius,Real.sqrt_mul hh,← mul_sub,mul_pow,Real.sq_sqrt hh]
  exact mul_le_mul_of_nonneg_left (root_bound (norm_nonneg _) (by positivity)) hh

private theorem miss_pointwise {h a r : ℝ} {i : AllMode} {μ : AllOcc}
    (hh : 0 ≤ h) (hr : 0 < r) (hμ : 2*r ≤ |radius h i μ - a|) (z : Labels) :
    r^2 * density μ z ≤ r^2 * (miss h i a r z * density μ z) +
      h * (noise i μ z * density μ z) := by
  have hd : 0 ≤ density μ z := sq_nonneg _
  rw [← mul_assoc,← mul_assoc h,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  by_cases hz : r ≤ |Real.sqrt h * ‖z i‖ - a|
  · rw [miss,if_pos hz,mul_one]
    exact le_add_of_nonneg_right ((sq_nonneg _).trans (radius_noise hh i μ z))
  rw [miss,if_neg hz,mul_zero,zero_add]
  have htri := abs_sub_le (radius h i μ) (Real.sqrt h * ‖z i‖) a
  rw [abs_sub_comm (radius h i μ) (Real.sqrt h * ‖z i‖)] at htri
  have hdif : r ≤ |Real.sqrt h * ‖z i‖ - radius h i μ| := by linarith
  refine le_trans ?_ (radius_noise hh i μ z)
  simpa only [sq_abs] using pow_le_pow_left₀ hr.le hdif 2

theorem conditional_miss {h a r : ℝ} {i : AllMode} {μ : AllOcc}
    (hh : 0 ≤ h) (hr : 0 < r) (hμ : 2*r ≤ |radius h i μ - a|) :
    r^2 - h ≤ r^2 * ∫ z, miss h i a r z * density μ z ∂law AllMode := by
  have h₀ := (mass μ).1.const_mul (r^2)
  have h₁ := (integrable_test (miss_measurable h i a r) (miss_bound h i a r) μ).const_mul (r^2)
  have h₂ := (noise_integral i μ).1.const_mul h
  have ht := integral_mono h₀ (h₁.add h₂) (miss_pointwise hh hr hμ)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_const_mul,(mass _).2,
    (noise_integral _ _).2,mul_one] at ht
  exact sub_le_iff_le_add.mpr ht

/-- Uniform in the state and in all occupation numbers. In particular,
for h ≤ r²/2 the occupation miss mass is at most twice the Husimi miss. -/
theorem occupation_miss {h a r : ℝ} {i : AllMode} (hh : 0 ≤ h) (hr : 0 < r)
    (x : Space) (E : Finset AllOcc) (he : ∀ μ ∈ E, 2*r ≤ |radius h i μ - a|) :
    (r^2 - h) * ∑ μ ∈ E, ‖x μ‖^2 ≤
      r^2 * (⟪x,operator (miss h i a r) (miss_measurable h i a r)
        (miss_bound h i a r) x⟫_ℂ).re := by
  have hs := radial_mixture (miss_measurable h i a r) (miss_bound h i a r)
    (miss_invariant h i a r) x
  have hnn (μ : AllOcc) : 0 ≤ ‖x μ‖^2 * ∫ z, miss h i a r z * density μ z ∂law AllMode :=
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun z =>
      mul_nonneg (miss_nonneg h i a r z) (sq_nonneg _)))
  have he' := (hs.summable.sum_le_tsum E (fun μ _ => hnn μ)).trans_eq hs.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (sq_nonneg _))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [mul_left_comm (r^2),mul_comm (r^2 - h)]
  exact mul_le_mul_of_nonneg_left (conditional_miss hh hr (he μ hμ)) (sq_nonneg _)

#print axioms occupation_miss

end Charge
end ADM.Quantum.AntiWick.Infinite.Packet
