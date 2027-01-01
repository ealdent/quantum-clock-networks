import GowdyVolumeUVSwap
import GowdyVolumeUVKet
import GowdyVolumeUVSpeed
import GowdyVolumeUVInfer

/-! # The logarithmic detector response of a fixed excited pair

A lower cutoff on absolute momentum bounds the frequency at a fixed
site. The comparison with the vacuum then costs at most a constant
times the step length, uniformly in the threshold. The constant may
depend on the site, so the limit here keeps that site fixed.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter MeasureTheory VolumeUVDirect
open Product (Op)
open Weyl (phase phase_norm)
open VolumeUVCdf (cdf cdf_difference)
open ArealFourier (tensor tensor_norm tensor_ae)
open ArealFree (lift)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {f : Weyl.H}
variable {A K d : ℝ}

theorem Realizes.fixed_pair_bound (hU : Realizes U L) (hf : ‖f‖ = 1)
    (hd : 0 < d) (hd' : ∀ᵐ k : ℝ, |k| < d → f k = 0) (A : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ c : ℝ,
      |cdf (U A (A+h) (tensor f (excite n Ω))) c -
        cdf (U A (A+h) (tensor f Ω)) c| ≤ C * |h| := by
  let W := 8*Real.pi*((n:ℝ)+1)/d
  obtain ⟨C₀,h₀,he₀⟩ := ket_lipschitz A W 0
  obtain ⟨C₁,_,he₁⟩ := ket_lipschitz A W 1
  have hC : 0 ≤ max C₀ C₁ := h₀.trans (le_max_left _ _)
  refine ⟨4 * max C₀ C₁,by positivity,?_⟩
  intro h hh c
  rw [mul_assoc]
  refine hU.swap_cdf hf A (A+h) (max C₀ C₁ * |h|) n (by positivity) ?_ c
  filter_upwards [hd'] with k hk hn j hj
  have hkd : d ≤ |k| := le_of_not_gt fun lt => hn (hk lt)
  have hw : |omega k n| ≤ W := by
    rw [omega,abs_div,abs_of_nonneg (by positivity : 0 ≤ 8*Real.pi*((n:ℝ)+1))]
    exact div_le_div_of_nonneg_left (by positivity) hd hkd
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (he₀ hw hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact (he₁ hw hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem Realizes.fixed_pair_rate (hU : Realizes U L) (hL : FiniteRate L A f)
    (hf : ‖f‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0)
    (hd : 0 < d) (hd' : ∀ᵐ k : ℝ, |k| < d → f k = 0) (n : ℕ) (c : ℝ) :
    Tendsto (fun h => (cdf (U A (A+h) (tensor f (excite n Ω))) c - cdf (tensor f Ω) c) /
      (h * scaleLog h)) (𝓝[≠] 0) (𝓝 (‖Weyl.integralF f c‖^2 * logCoeff A)) := by
  obtain ⟨C,_,hc⟩ := hU.fixed_pair_bound hf hd hd' A n
  obtain ⟨D,_,he⟩ := hU.cdf_drift hL hs hf
  refine log_transfer (A := A) (C := C+D)
    (y := fun h => cdf (U A (A+h) (tensor f (excite n Ω))) c)
    (VolumeUVDensity.derivative vacuum_unit hs c) ?_
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one] with h hh
    exact (abs_lt.mpr hh).le
  filter_upwards [hsmall,he] with h hh hr
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hc h hh c) (hr c))

#print axioms Realizes.fixed_pair_bound
#print axioms Realizes.fixed_pair_rate

end ADM.Gowdy.VolumeUV
