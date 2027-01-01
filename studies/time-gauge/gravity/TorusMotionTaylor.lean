import TorusMotionTaylorMean

/-! # Quadratic kinetic remainder in the energy norm -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 880000

variable {s c : ℝ}

theorem remainder_lip (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s, center s),
      waveQ p.1 = waveQ p.2 →
      |remainder u p.1 - remainder u p.2| ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2)^2 := by
  obtain ⟨K,hK,h⟩ := Taylor.remainder_lip_low u
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with p hp he
  exact (hp he).trans (mul_le_mul (mul_le_mul_of_nonneg_left (low_lipschitz _ _) hK.le)
    (pow_le_pow_left₀ (M_nonneg _) (M_waveQ_le_G _) _) (sq_nonneg _) (by positivity))

theorem restK_vacuum (z z₀ : Q) (X : Tensor R) : restK z z₀ X 0 = 0 := by
  simp only [restK,diffK,kappa,slopeK,LatticeLift.kin_zero_left,TorusMetric.normal,
    both_act,zero_act,zero_pair,mul_zero,smul_zero,zero_smul,sub_zero]

namespace Taylor

/-- Remove all momenta but retain scale and the whole metric perturbation. -/
def staticPart (d : Input) : Input := (d.1,d.2.1,0)

theorem static_tendsto (s : ℝ) : Tendsto staticPart (𝓝 (center s)) (𝓝 (center s)) :=
  (show Continuous staticPart by unfold staticPart; fun_prop).tendsto (center s)

theorem static_dist (d : Input) : ‖low (staticPart d) - low d‖ = ‖d.2.2.1‖ := by
  simp [low,staticPart,Prod.norm_def]

theorem static_zero (u : Atlas s c) {d : Input} (h : Ball s u.t (low (staticPart d))) :
    remainder u (staticPart d) = 0 := by
  have hp : u.P (low (staticPart d)) = 0 :=
    Osgood.Static.momentum_zero (u:=u) (r:=d.1) (e:=d.2.1.1) h
  rw [remainder,hp,restK_vacuum,map_zero]

end Taylor

/-- The coefficient vanishes whenever the homogeneous shear momentum does.
The oscillatory momenta are unrestricted in this neighborhood. -/
theorem remainder_momentum (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (center s),
      |remainder u d| ≤ K * ‖d.2.2.1‖ * M (waveQ d)^2 := by
  obtain ⟨K,hK,h⟩ := Taylor.remainder_lip_low u
  have ht := Taylor.static_tendsto s
  have hp : Tendsto (fun d : Input => (Taylor.staticPart d,d))
      (𝓝 (center s)) (𝓝 (center s, center s)) := ht.prodMk_nhds tendsto_id
  refine ⟨K,hK,?_⟩
  filter_upwards [hp.eventually h,ht.eventually ((low_tendsto s).eventually u.near)]
    with d hd hb
  simpa only [Taylor.static_zero u hb,zero_sub,abs_neg,Taylor.static_dist] using hd rfl

theorem remainder_small (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), |remainder u d| ≤ ε * G (waveQ d)^2 := by
  obtain ⟨K,hK,h⟩ := remainder_momentum u
  have ht : Tendsto (fun d : Input => K * ‖d.2.2.1‖) (𝓝 (center s)) (𝓝 0) := by
    simpa [center] using (show Continuous (fun d : Input => K * ‖d.2.2.1‖)
      by fun_prop).tendsto (center s)
  filter_upwards [h,ht.eventually (gt_mem_nhds he)] with d hd hε
  exact hd.trans (mul_le_mul (le_of_lt hε)
    (pow_le_pow_left₀ (M_nonneg _) (M_waveQ_le_G _) _) (sq_nonneg _) he.le)

#print axioms remainder_lip
#print axioms restK_vacuum
#print axioms Taylor.static_tendsto
#print axioms Taylor.static_dist
#print axioms Taylor.static_zero
#print axioms remainder_momentum
#print axioms remainder_small
end ADM.Quantum.Motion
