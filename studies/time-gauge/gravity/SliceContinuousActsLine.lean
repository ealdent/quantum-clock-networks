import SliceContinuousActsBase

/-! # Admissibility of the actual surface lines and the event-preserving slope -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
open Sample.Binary (site inclined inclined_jet inclined_good inclined_origin)
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E} {F : Ω → Frame}
  {A U : Surface} {Z z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K L R : Module.End ℂ ↥𝒟} {μ : V →L[ℝ] ℝ} {v : E}


omit [CompactSpace Ω] [TopologicalSpace Ω] in
theorem Admissible.incline (hz : Z ∈ Multi.common F) : Admissible F (inclined Z) := by
  refine ⟨?_,by rwa [inclined_origin]⟩
  exact fun _ _ => .of_forall (fun _ => (contDiff_const.add Z.2.contDiff).contDiffAt)

omit [CompactSpace Ω] in
theorem admissible_line (H : SmoothFamily F) (ha : Admissible F A) (hu : Regular site V U) :
    ∀ᶠ t in 𝓝 (0:ℝ), Admissible F (line A U t) := by
  have hx : (0:X) ∈ site := by simp [site]
  have hd := Deformation.jet_line_deriv
    ((ha.1 0 hx).self_of_nhds.differentiableAt (by simp))
    ((hu 0 hx).self_of_nhds.differentiableAt (by simp))
  have hz : jet (line A U 0) 0 ∈ Multi.common F := by rw [line_zero]; exact ha.2
  filter_upwards [hd.continuousAt.eventually (H.open_common.eventually_mem hz)] with t ht
  exact ⟨(Plot.line ha.1 hu t).regular,ht⟩

theorem linear_regular (l : Cov) : Regular site ℝ l :=
  fun _ _ => .of_forall fun _ => l.contDiff.contDiffAt

theorem pulse_jet {f : Frame} (hz : Z ∈ f.dom) (l : Cov) :
    jet (deform f l 0 (inclined Z)) 0 = (0,l.smulRight (f.n Z)) := by
  have he : ContDiffAt ℝ ∞ (inclined Z) 0 := (contDiff_const.add Z.2.contDiff).contDiffAt
  have hn : jet (inclined Z) 0 ∈ f.dom := by rwa [inclined_origin]
  refine Prod.ext (by simp [jet,deform]) ?_
  change fderiv ℝ (deform f l 0 (inclined Z)) 0 = l.smulRight (f.n Z)
  ext1 x
  rw [Deformation.deform_spatial he hn l.differentiableAt
    (show DifferentiableAt ℝ (0 : X → X) 0 from differentiableAt_const _)]
  simp [inclined_origin,l.hasFDerivAt.fderiv,ContinuousLinearMap.smulRight_apply]

theorem raised_origin (f : Frame) (l : Cov) (Z : Jet) :
    compose f 1 0 l 0 (inclined Z) 0 = Z.2 (f.up Z l) := by
  have hh : fderiv ℝ (inclined Z) 0 = Z.2 := congrArg Prod.snd (inclined_origin Z)
  simp [compose,deform,shiftBracket,lapseBracket,inclined_origin,hh,l.hasFDerivAt.fderiv]
#print axioms Admissible.incline
#print axioms admissible_line
#print axioms linear_regular
#print axioms pulse_jet
#print axioms raised_origin

end ContinuousMeter

end ADM.Slice
