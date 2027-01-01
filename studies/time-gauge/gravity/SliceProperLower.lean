import SliceProperMeter
import SliceHardyEnergy

/-! # Energy and nonzero error for a proper-time table on any semibounded group -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Resolve Pair GroupLaw
variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {U : ℝ → Op E} {D : Detector ι E}
  {d e L : ℝ} {x : ↥(GroupLaw.domain U)}
variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

/-- The generator and floor both refer to the original group parameter. -/
theorem confidence_floor (hu : GroupLaw U) (hl : Lower U L) (hx : ‖x.val‖ = 1)
    (hd : 0 < d) (he : 0 ≤ e) (hT : 144*d ≤ slow c*T)
    (h : Records b γ U D x.val T d e) :
    Real.exp (-56*(d/slow c)*((⟪x.val,energy U x⟫_ℂ).re-L)) / 4 ≤ e := by
  have hm := (rates u.branch).1
  apply Confidence.confidence_floor _ hu hl hx (div_pos hd hm) he _ (reverse q b h)
  rwa [← mul_div_assoc,div_le_iff₀ hm,mul_comm T]

theorem energy_lower (hu : GroupLaw U) (hl : Lower U L) (hx : ‖x.val‖ = 1)
    (hd : 0 < d) (he : 0 ≤ e) (hT : 144*d ≤ slow c*T)
    (h : Records b γ U D x.val T d e) :
    slow c * Real.log (1/(4*e)) / (56*d) ≤ (⟪x.val,energy U x⟫_ℂ).re-L := by
  have hb := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp
    (confidence_floor q b hu hl hx hd he hT h)
  rw [mul_comm e] at hb
  have hz := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hz
  have hm := (rates u.branch).1
  rw [one_div,Real.log_inv,div_le_iff₀ (by positivity)]
  field_simp at hz
  linarith only [hz]

theorem hardy_lower {D : Detector ι Hardy.Space} {x : ↥(GroupLaw.domain Hardy.flow)}
    (hx : ‖x.val‖ = 1) (hd : 0 < d) (he : 0 ≤ e) (hT : 144*d ≤ slow c*T)
    (h : Records b γ Hardy.flow D x.val T d e) :
    slow c * Real.log (1/(4*e)) / (56*d) ≤ (⟪x.val,energy Hardy.flow x⟫_ℂ).re := by
  simpa only [sub_zero] using energy_lower q b Hardy.group Hardy.floor hx hd he hT h

#print axioms confidence_floor
#print axioms energy_lower
#print axioms hardy_lower
end ADM.Slice.Proper
