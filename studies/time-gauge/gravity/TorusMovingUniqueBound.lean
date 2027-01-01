import TorusMovingMaterial
import TorusMovingSlope
import TorusMovingSkew
import TorusOrbitBoundGraph
import TorusOsgoodDynamics

/-! # Transport along the unclipped classical Hamiltonian -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken)
open TorusAtlas.Clip (Window domain mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε ε' D C K P t : ℝ} {u : Atlas s c}
  {d z v : Input} {γ η : ℝ → Input}

open MeasureTheory

/-- Scalar balance needs no continuity of the derivative. Its Osgood
bound and the measurability of real derivatives give integrability. -/
theorem balance_of_motion {Y : ℝ → ℝ} (hT : 0 ≤ T) (hD : 0 < D) (hp : 0 ≤ P)
    (hd : ∀ t, |t| ≤ T → DifferentiableAt ℝ Y t)
    (he : Osgood.Transport D P T Y (deriv Y)) : Balance T 0 Y (deriv Y) := by
  have hi : IntervalIntegrable (deriv Y) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ((neg_nonpos.mpr hT).trans hT)).mpr
    refine IntegrableOn.of_bound (isCompact_Icc.measure_lt_top)
      (measurable_deriv Y).aestronglyMeasurable (P * (D / exp 1)) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs]
    obtain ⟨ha,hb⟩ := he r (abs_le.mpr hr)
    exact hb.trans (mul_le_mul_of_nonneg_left (phi_max hD ha) hp)
  simpa only [zero_mul] using derivative_balance hi hi (ε:=0)
    (fun r hr => (hd r hr).hasDerivAt) (fun r _ => by simp)

namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- For a strong reference this holds at every state on the same slice
in the entire window. No velocity summability enters this estimate. -/
theorem plain_transport (h : LocalBounds u a K C) :
    ∃ D > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ t (d : Input), |t| ≤ T → d.1 = s+t → d ∈ domain s a →
      let E := energy u d (γ t)
      0 ≤ E ∧ E ≤ D / exp 1 ∧
        |partialTime (detector u T ε γ) (weaken d) +
          plainDar (energyJet (detector u T ε γ) (weaken d)) (clockJet u d)| ≤
        P * Osgood.phi D E := by
  obtain ⟨D,hD,A,hA,ha⟩ := q.material h
  obtain ⟨B,hB,hb⟩ := q.slope h.window h.one h.upper
  have hm : 1 ≤ max K B := h.one.trans (le_max_left _ _)
  obtain ⟨J,hJ,hj⟩ := q.skew h.window _ hm
  have hJ₀ := zero_le_one.trans hJ
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D,hD₀,A+J,add_nonneg hA hJ₀,?_⟩
  intro t d ht hs hd E
  have hc := h.control _ hd _ (q.in_domain ht) (hs.trans (q.scale_at ht).symm)
  have hg := (hb t d ht hs hd).1
  have hx := hj t d 0 0 ht hs hd (hc.enlarge (le_max_left _ _))
    (fun g => (hg g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  rw [fullDar_origin h.window.pos,fullDar_origin h.window.pos] at hx
  obtain ⟨h₀,h₁⟩ := ha t d ht hs hd
  refine ⟨hc.pos,h₀.trans (phi_max hD₀ hc.pos),?_⟩
  have hh := mul_le_mul_of_nonneg_left h₀ hJ₀
  apply abs_le.mpr
  constructor <;> linarith only [hh,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp hx).1,(abs_le.mp hx).2]

#print axioms balance_of_motion
#print axioms plain_transport

end Segment
end ADM.Quantum.Motion.Moving
