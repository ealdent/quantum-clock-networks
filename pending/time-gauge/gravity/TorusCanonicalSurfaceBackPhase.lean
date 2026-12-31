import TorusCanonicalSurfaceBackReport

/-! # Both signatures are stable, including at prescribed large strengths -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}
variable {h : ℝ} {n : ℕ} {r : ℝ} {x : Fock.Space} {y : ↥neutral}

theorem Trial.phase_pow (b : Trial) (r : ℝ) (j : ℕ) (hj : 0 < j) :
    b.phase (r/j) ^ j = b.phase r := by
  rw [Trial.phase,Trial.phase,← Complex.exp_nat_mul]
  congr 1
  have hp : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  push_cast
  field_simp

theorem Trial.prob_im (b : Trial) (hx : ‖x‖ = 1) (r : ℝ) :
    b.prob x r = (1 - (b.phase r).im)/2 := by
  rw [Trial.prob,ADM.Slice.GraphFlux.chance_eq b.test.space b.admissible hx,
    Trial.phase,Complex.exp_ofReal_mul_I_im,neg_mul,neg_mul,Real.sin_neg,sub_neg_eq_add]

namespace Back
variable {ω z d : ℂ}

theorem ratio (hd : 1/2 < ‖d‖) (he : 0 < ε) (hz : ‖z - ω*d‖ < ε) :
    ‖z/d - ω‖ < 2*ε := by
  have hp : 0 < ‖d‖ := lt_trans (by norm_num) hd
  rw [div_sub' (norm_pos_iff.mp hp),mul_comm d ω,norm_div,div_lt_iff₀ hp]
  exact hz.trans_le (by nlinarith [mul_lt_mul_of_pos_left hd he])

/-- Nonzero phase gives a nonzero change of at least a fixed size. -/
theorem change (hd : 1/2 < ‖d‖) (hz : ‖z - ω*d‖ < ‖ω-1‖/4) :
    ‖ω-1‖/4 < ‖z-d‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (ω*d) z d
  rw [show ω*d-d = (ω-1)*d by ring,norm_mul,norm_sub_rev (ω*d)] at h
  linarith only [h,hz,mul_le_mul_of_nonneg_left hd.le (norm_nonneg (ω-1))]

/-- Division uses only the independently measured characteristic.
The final power is a classical computation on expectation values. -/
def estimate (j : ℕ) (d z : ℂ) : ℝ := (1 - ((z/d)^j).im)/2

theorem power_continuity (j : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℂ, ‖v‖ = 1 → ‖u-v‖ < δ → ‖u^j-v^j‖ < ε := by
  have hc : Continuous (fun z : ℂ => z^j) := continuous_id.pow j
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 2).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,fun u v hv hd => ?_⟩
  have hu : ‖u‖ ≤ 2 := by
    linarith only [(lt_min_iff.mp hd).1,norm_le_norm_sub_add u v,hv]
  rw [← dist_eq_norm]
  apply hh
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  · rw [Metric.mem_closedBall,dist_zero_right,hv];norm_num
  · rw [dist_eq_norm]
    exact (lt_min_iff.mp hd).2

theorem estimate_ok (b : Trial) (hx : ‖x‖ = 1) (r : ℝ) {j : ℕ} (hj : 0 < j)
    (he : 0 < ε) (hz : ‖(z/d)^j-(b.phase (r/j))^j‖ < ε) :
    |estimate j d z - b.prob x r| < ε := by
  rw [b.phase_pow _ _ hj] at hz
  have hh := (Complex.abs_im_le_norm _).trans_lt hz
  rw [Complex.sub_im,abs_lt] at hh
  rw [estimate,b.prob_im hx,abs_lt]
  constructor <;> linarith

#print axioms Trial.phase_pow
#print axioms Trial.prob_im
#print axioms ratio
#print axioms change
#print axioms power_continuity
#print axioms estimate_ok
end Back
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
