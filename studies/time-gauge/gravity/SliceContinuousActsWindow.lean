import SliceContinuousActsTilt
import SliceContinuousGeometryWindow

/-! # Construct physical test surfaces from continuity of the normal derivative alone -/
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


open Cone

omit [CompactSpace Ω] in
theorem SmoothFamily.directional (H : SmoothFamily F) (hz : z ∈ Multi.common F)
    (he : ∀ ξ, (F ξ).n z = e) (ξ₀ : Ω) (l : Cov) :
    Continuous (fun ξ => l ((F ξ).up z l)) := by
  let μ := l.comp (pull (F ξ₀) z)
  have hc := H.derivative_slice hz
  have hd : Continuous (fun ξ => μ (fderiv ℝ (F ξ).n z (0,l.smulRight e))) :=
    μ.continuous.comp (hc.clm_apply continuous_const)
  apply hd.congr
  intro ξ
  rw [← he ξ,Sample.Binary.mixed_normal (hz ξ),Sample.Binary.cross,
    (F ξ).unit z (hz ξ),neg_neg,one_smul]
  exact congrArg l (pull_space (hz ξ₀) _)

theorem SmoothFamily.tilts (H : SmoothFamily F) (hz : z ∈ Multi.common F)
    (he : ∀ ξ, (F ξ).n z = e) (ξ₀ : Ω) (l : Cov) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r : Tilt Ω, r.Realizes F z e l ∧ r.t = t ∧ r.a = 1/2 := by
  refine tilts_of_window F hz he l ?_ (H.directional hz he ξ₀ l)
  have h₀ : slant z e l 0 ∈ Multi.common F := by rwa [slant_zero]
  exact (slant_continuous z e l).continuousAt.eventually (H.open_common.eventually_mem h₀)
#print axioms SmoothFamily.directional
#print axioms SmoothFamily.tilts

end ContinuousMeter

end ADM.Slice
