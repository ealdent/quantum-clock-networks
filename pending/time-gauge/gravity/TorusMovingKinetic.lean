import TorusMovingKineticLower
import TorusMovingKineticPrice

/-! # Leading kinetic comparison for the moving reference

A single potential is kept fixed in the difference estimate. Neither
equality of scale nor constancy of the free position increment is needed.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

/-- The step parameter need only dominate the motion of the reference.
The two momentum-increment estimates account for the other endpoint. -/
theorem kinetic_step (b : Gauge u) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      ∀ (f : R) (δ Y y : ℝ), ‖p.2.2 - p.1.2‖ ≤ δ → 0 ≤ Y → 0 ≤ y →
      let B := momentum u p.1.1 p.1.2
      let B' := momentum u p.2.1 p.2.2
      let U := reduce (g (u.core p.1.2)).b B f
      M B ≤ K*Y → M (hess f) ≤ K*Y → W (divT chart B) ≤ K*Y →
      M (B'-B) ≤ K*δ*Y → W (divT chart (B'-B)) ≤ K*δ*Y →
      M U ≤ K*y → W (grad chart f) ≤ K*y →
      |Kinetic b p.2.1 p.2.2 - Kinetic b p.1.1 p.1.2| ≤ C * δ * Y * (y + δ * Y) := by
  obtain ⟨C,hc,h⟩ := Kinetic.near_diff b
  refine ⟨Kinetic.price C K,Kinetic.price_pos hc hK,?_⟩
  have ht : Tendsto (fun p : Duo × Duo => (p.2.2,p.1.2))
      (𝓝 (diagonal s,diagonal s)) (𝓝 (diagonal s)) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.prodMk_nhds
      (continuous_snd.comp continuous_fst).continuousAt.tendsto
  have hv := Kinetic.near b (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually h,ht.eventually (hv.prod_nhds hv)] with
    p hp hj f δ Y y hδ hY hy
  exact (hp.le (mul_le_mul_of_nonneg_left hδ hc.le)).estimate
    hc hK ((norm_nonneg _).trans hδ) hY hy hj.2 hj.1

theorem kinetic_diff (b : Gauge u) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      ∀ (f : R) (Y y : ℝ), 0 ≤ Y → 0 ≤ y →
      let δ := ‖p.2.1 - p.1.1‖ + ‖p.2.2 - p.1.2‖
      let B := momentum u p.1.1 p.1.2
      let B' := momentum u p.2.1 p.2.2
      let U := reduce (g (u.core p.1.2)).b B f
      M B ≤ K*Y → M (hess f) ≤ K*Y → W (divT chart B) ≤ K*Y →
      M (B'-B) ≤ K*δ*Y → W (divT chart (B'-B)) ≤ K*δ*Y →
      M U ≤ K*y → W (grad chart f) ≤ K*y →
      |Kinetic b p.2.1 p.2.2 - Kinetic b p.1.1 p.1.2| ≤ C * δ * Y * (y + δ * Y) := by
  obtain ⟨C,hc,h⟩ := kinetic_step b (zero_lt_one.trans_le hK)
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with p hp f Y y hY hy
  exact hp f _ Y y (le_add_of_nonneg_left (norm_nonneg (p.2.1 - p.1.1))) hY hy

#print axioms kinetic_lower
#print axioms kinetic_step
#print axioms kinetic_diff
end ADM.Quantum.Motion.Moving
