import GowdyVolumeUVHighBase

/-! # Full norm estimate in a coherent superposition of signed scale momenta -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)
open VolumeSubtract (run run_ae)
open ArealWindow (event_ae)
open VolumeFlow (left)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ}

/-- The comparison evolves the vacuum first and moves the excitation
to the output, together with a reciprocal momentum phase. -/
def highComparison (U : ℝ → ℝ → Op State) (a b : ℝ) (f : Weyl.H) (n : ℕ) :=
  lift (excite n) (run (transit a b n) (U a b (tensor f Ω)))

def discrepancy (L : ℝ → ℝ → ℂ) (a b : ℝ) (f : Weyl.H) (n : ℕ) (k : ℝ) :=
  (L b k * conj (L a k) * f k) • (tower k a b (excite n Ω) -
    phase (-(transit a b n / k)) • excite n (tower k a b Ω))

theorem Realizes.discrepancy_ae (h : Realizes U L) (a b : ℝ) (f : Weyl.H) (n : ℕ) :
    ⇑(U a b (tensor f (excite n Ω)) - highComparison U a b f n) =ᵐ[volume]
      discrepancy L a b f n := by
  unfold highComparison
  filter_upwards [Lp.coeFn_sub (U a b (tensor f (excite n Ω))) (highComparison U a b f n),
    h.action a b (tensor f (excite n Ω)), h.action a b (tensor f Ω),
    tensor_ae f (excite n Ω),tensor_ae f Ω,
    ArealFree.lift_ae (excite n) (run (transit a b n) (U a b (tensor f Ω))),
    run_ae (transit a b n) (U a b (tensor f Ω))]
    with k hs h₁ h₂ h₃ h₄ h₅ h₆
  unfold highComparison at hs
  rw [hs,Pi.sub_apply,h₁,h₅,h₆,h₂,h₃,h₄,neg_div,discrepancy]
  simp only [map_smul,smul_sub,smul_smul]
  rw [mul_comm (phase _)]

theorem Realizes.comparison_limit (h : Realizes U L) (a b : ℝ) (f : Weyl.H) :
    Tendsto (fun n => U a b (tensor f (excite n Ω)) - highComparison U a b f n)
      atTop (𝓝 0) := by
  have hi : Integrable (fun k => ‖f k‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  refine VolumeProp.dominated (Y := (0:State)) (g := (0 : ℝ → Radiation)) (h.discrepancy_ae a b f)
    (Lp.coeFn_zero _ _ _) ?_ (hi.const_mul 4) ?_
  · filter_upwards [k_nonzero] with k hk
    have h₁ := (tower_excited hk a b).const_smul (L b k * conj (L a k) * f k)
    rw [smul_zero] at h₁
    exact h₁
  refine Eventually.of_forall fun n => ?_
  filter_upwards [h.unit_pair a b] with k hk
  rw [Pi.zero_apply,sub_zero,discrepancy,norm_smul,norm_mul,hk,one_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg (f k))) 2).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,excite_norm,norm_smul,phase_norm,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,vacuum_unit]
  ring

#print axioms highComparison
#print axioms Realizes.discrepancy_ae
#print axioms Realizes.comparison_limit

end ADM.Gowdy.VolumeUV
