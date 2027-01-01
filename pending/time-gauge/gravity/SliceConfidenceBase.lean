import SliceResolve
import SliceHardyLocalize
import SliceConfidenceReturn

/-! # Uniform accuracy controls every resolvable return amplitude -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy GroupLaw
variable {ι : Type} [Fintype ι] {a T δ ε : ℝ}

open Resolve
def Accurate (D : Detector ι Space) (x : Space) (T δ ε : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T/4 → 1-ε ≤ D.success δ t (Hardy.flow t x)

omit [Fintype ι] in
theorem flow_unit {x : Space} (hx : ‖x‖ = 1) (t : ℝ) : ‖Hardy.flow t x‖ = 1 := by
  rw [← embed.norm_map,intertwine,LinearIsometryEquiv.norm_map,embed.norm_map,hx]

variable {D : Detector ι Space} {x : Space}

theorem Accurate.pair (h : Accurate D x T δ ε) (hx : ‖x‖ = 1) (hd : 0 ≤ δ)
    (he : 0 ≤ ε) {t : ℝ} (ht : 2*δ < |t|) (hu : |t| ≤ T/2) :
    ‖⟪x,Hardy.flow t x⟫_ℂ‖ ≤ 2*Real.sqrt ε := by
  have hv : |t/2| ≤ T/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hw : |-(t/2)| ≤ T/4 := by rwa [abs_neg]
  have ha := D.overlap (flow_unit hx (-(t/2))) (flow_unit hx (t/2)) hd he
    (by rw [show t/2 - -(t/2) = t by ring]; exact ht) (h _ hw) (h _ hv)
  rw [← Hardy.group.inner (-(t/2)) x,← ContinuousLinearMap.mul_apply,← Hardy.group.add,
    show -(t/2)+t=t/2 by ring]
  exact ha

#print axioms flow_unit
#print axioms Accurate.pair

end Confidence

end ADM.Slice
