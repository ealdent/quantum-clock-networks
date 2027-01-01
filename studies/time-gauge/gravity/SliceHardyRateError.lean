import SliceHardyRateMeter
import SliceHardyBoost

/-! # Simultaneous absolute and increment errors from a discarded Fourier tail -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

variable {ξ : H} (q : Launch u a j p T ε γ)

/-- Dimensionless rate loss, independent of the choice of launch and detector scale. -/
def rateLoss (n : ℕ) (ξ : H) : ℝ :=
  4 * rateFactor * ‖discarded n (Gowdy.Weyl.fourier ξ)‖

theorem rateLoss_limit (ξ : H) : Tendsto (fun n => rateLoss n ξ) atTop (𝓝 0) := by
  simpa only [rateLoss,mul_zero] using (discarded_tendsto (Gowdy.Weyl.fourier ξ)).const_mul
    (4*rateFactor)

private theorem packet_re_bound {A : Op H} {f : ℝ → ℂ}
    (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) (n : ℕ) (hn : ‖ξ‖ = 1) :
    |(⟪embed (packet n ξ),A (embed (packet n ξ))⟫_ℂ).re - (⟪ξ,A ξ⟫_ℂ).re| ≤
      4 * ‖A‖ * ‖discarded n (Gowdy.Weyl.fourier ξ)‖ := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((packet_expectation_bound ha n hn).trans ?_)
  exact (mul_le_mul_of_nonneg_left (packet_error_le n hn)
    (by positivity : 0 ≤ 2 * ‖A‖)).trans_eq (by ring)

theorem packet_bias (n : ℕ) (hn : ‖ξ‖ = 1) (t : ℝ) :
    |Family.probability q (embed (packet n ξ)) t - Family.probability q ξ t| ≤
      ‖discarded n (Gowdy.Weyl.fourier ξ)‖ := by
  rw [Family.probability_eq,Family.probability_eq,LinearIsometry.norm_map,packet_unit,hn,
    add_sub_add_left_eq_sub]
  refine (packet_re_bound (shear_ae q t) n hn).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Family.shear_norm q t])

/-- Compare the increment as one observable, preserving a factor of |t-r|. -/
theorem packet_increment_error (n : ℕ) (hn : ‖ξ‖ = 1) (r t : ℝ) :
    |(Family.probability q (embed (packet n ξ)) t - Family.probability q (embed (packet n ξ)) r)
      - (Family.probability q ξ t - Family.probability q ξ r)| ≤
    rateLoss n ξ * Quantum.Motion.Readout.speed u a j p * |t-r| := by
  have hm := packet_re_bound (shear_sub_ae q r t) n hn
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hm
  simp only [Family.probability_eq,add_sub_add_left_eq_sub]
  refine hm.trans ?_
  unfold rateLoss
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shear_increment q r t) (by norm_num : (0:ℝ) ≤ 4))
    (norm_nonneg _)).trans_eq (by ring)

theorem packet_rate_finite (n : ℕ) (hn : ‖ξ‖ = 1) (hξ : Supported (Family.center T) ξ)
    (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) (hrt : r ≤ t) :
    (1 - rateLoss n ξ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
      Family.probability q (embed (packet n ξ)) t - Family.probability q (embed (packet n ξ)) r := by
  have he := packet_increment_error q n hn r t
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at he
  linarith only [(abs_le.mp he).1,Family.probability_rate q hn hξ hr ht hrt]

#print axioms rateLoss_limit
#print axioms packet_bias
#print axioms packet_increment_error
#print axioms packet_rate_finite

end ADM.Slice.Hardy
