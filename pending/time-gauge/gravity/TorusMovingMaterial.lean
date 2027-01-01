import TorusMovingDerivative
import TorusMovingAlong

/-! # An Osgood bound along a curved Hamiltonian path, before clipping -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- Derivative with both endpoints following the reference velocity. -/
theorem material_rate (h : LocalBounds u a K C) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (t : ℝ) (d : Input), |t| ≤ T → d.1 = s+t → d ∈ domain s a →
      |partialTime (detector u T ε γ) (weaken d) +
        plainDar (energyJet (detector u T ε γ) (weaken d)) (clockJet u (γ t))| ≤
      P * (strength d (γ t) * sqrt (energy u d (γ t))) := by
  obtain ⟨V,hV,hv⟩ := q.step_bound
  have hv₀ := zero_le_one.trans hV
  refine ⟨C*(2*V),mul_nonneg h.good.le (by positivity),?_⟩
  intro t d ht hs hd
  have he := hs.trans (q.scale_at ht).symm
  have hj := h.step d hd (γ t) (q.in_domain ht) he
  let v := fun x : ℝ => γ (t+x) - γ t
  have h₀ : v 0 = 0 := by simp [v]
  have h₁ : ContinuousAt v 0 := by
    have hc : ContinuousAt γ (t+0) := by
      rw [add_zero]
      exact (q.smooth t (q.in_time ht)).continuousAt
    exact (hc.comp (show ContinuousAt (fun x => t+x) 0 by fun_prop)).sub continuousAt_const
  have hu : HasDerivAt (fun x => energy u (d + v x) (γ t + v x))
      (partialTime (detector u T ε γ) (weaken d) +
        plainDar (energyJet (detector u T ε γ) (weaken d)) (clockJet u (γ t))) 0 := by
    have eq (x : ℝ) : γ t + v x = γ (t+x) := by unfold v; abel
    simp_rw [eq]
    exact q.along h.window hd ht hs
  exact (hj.differentiate h.good hv₀ he h₀ h₁ (hv _ ht) hu).trans_eq (by ring)

theorem material (h : LocalBounds u a K C) :
    ∃ D ≥ (1:ℝ), ∃ P ≥ (0:ℝ),
      ∀ (t : ℝ) (d : Input), |t| ≤ T → d.1 = s+t → d ∈ domain s a →
      let E := energy u d (γ t)
      E ≤ Osgood.phi D E ∧
      |partialTime (detector u T ε γ) (weaken d) +
        plainDar (energyJet (detector u T ε γ) (weaken d)) (clockJet u (γ t))| ≤
      P * Osgood.phi D E := by
  obtain ⟨D,hD,hb⟩ := q.range h.window
  obtain ⟨A,hA,hu⟩ := q.material_rate h
  obtain ⟨B,hB,hv⟩ := h.loss
  refine ⟨D,hD,A*B,mul_nonneg hA hB,?_⟩
  intro t d ht hs hd E
  have he := hs.trans (q.scale_at ht).symm
  have hz := q.in_domain ht
  have hr := hb d hd
  rw [q.detector_at ht hs] at hr
  refine ⟨cost_phi (h.control _ hd _ hz he).pos hr,?_⟩
  rw [mul_assoc]
  exact (hu t d ht hs hd).trans (mul_le_mul_of_nonneg_left
    (hv d hd _ hz he D hD hr) hA)

end Segment

#print axioms Segment.material_rate
#print axioms Segment.material

end ADM.Quantum.Motion.Moving
