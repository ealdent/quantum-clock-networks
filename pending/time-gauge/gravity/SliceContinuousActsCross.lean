import SliceContinuousActsProbe

/-! # The mixed derivative taken in the uniform topology -/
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


theorem Readout.deriv_apply {p : ℝ → C(Ω,ℝ)} {u : C(Ω,ℝ)}
    (hp : HasDerivAt p u 0) (v : E) (c : ℂ) :
    HasDerivAt (fun t => c • D.avg (p t) v) (c • D.avg u v) 0 := by
  let L : C(Ω,ℝ) →L[ℝ] E :=
    ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).comp D.avg
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hp).const_smul c

theorem linear_line {f : Frame} (hz : Z ∈ f.dom) (l : Cov) :
    HasDerivAt (fun t => jet (line (inclined Z) (deform f l 0 (inclined Z)) t) 0)
      (0,l.smulRight (f.n Z)) 0 := by
  have hx : (0:X) ∈ site := by simp [site]
  have hg := inclined_good hz
  have hu := hg.deform (linear_regular l) (regular_zero site)
  rw [← pulse_jet hz l]
  exact Deformation.jet_line_deriv
    ((hg.regular 0 hx).self_of_nhds.differentiableAt (by simp))
    ((hu 0 hx).self_of_nhds.differentiableAt (by simp))

variable (α : Acts F D l h B 𝒟 K L R)
include α

theorem Acts.cross_along (H : SmoothFamily F) (hz : Z ∈ Multi.common F)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n Z (0,l.smulRight ((F η).n Z))) =
      p η * u ξ) (v : E) :
    Along (K (α.center Z.1 μ v)).val (inclined Z)
      (fun η => deform (F η) l 0 (inclined Z)) p
      ((-Complex.I * (h:ℂ)) • D.avg u v) := by
  intro η
  have hs : ∀ ξ, (p η • u) ξ = μ (fderiv ℝ (F ξ).n Z (0,l.smulRight ((F η).n Z))) :=
    fun ξ => (hm η ξ).symm
  have hd := H.deriv_N μ (linear_line (hz η) l) (by simp [inclined_origin]) hz hs
  have he := Readout.deriv_apply (D:=D) hd v (-Complex.I * (h:ℂ))
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_comm] at he
  apply he.congr_of_eventuallyEq
  have hu := (inclined_good (hz η)).deform (linear_regular l) (regular_zero site)
  filter_upwards [admissible_line H (Admissible.incline hz) hu] with t ht
  exact α.unit_mark (Z:=Z) H ht (by simp [line_apply,deform,inclined]) μ v
#print axioms Readout.deriv_apply
#print axioms linear_line
#print axioms Acts.cross_along

end ContinuousMeter

end ADM.Slice
