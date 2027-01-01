import SliceEndpointNormals

/-! # Sharpness of the ambient metric from six families of actual brackets -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
open Pair ContinuousMeter Cone
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {z : Jet} {l : Cov}
  {D : Readout Ω E} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
  (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z))
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K : Module.End ℂ ↥𝒟} {P Q : Cov → Module.End ℂ ↥𝒟}
  (α : ∀ l, Acts F D l h B 𝒟 K (P l) (Q l))


include H hz hr in
theorem local_classification (hc : NormalCommute D F) (hh : h ≠ 0) :
    SixCurves α z ξ₀ ↔ ∀ f : C(Ω,ℝ),
      (∀ ξ η, (F ξ).g z.1 = (F η).g z.1 → f ξ = f η) → f ∈ D.sharp :=
  (six_curves_iff H hz ξ₀ hr α hc hh).trans (sixBands_iff_metric D H hz ξ₀ hr)

include H hz hr in
theorem launch_separating (hc : NormalCommute D F) (hh : h ≠ 0)
    (hi : Function.Injective fun ξ => (F ξ).g z.1) :
    SixCurves α z ξ₀ ↔ D.sharp = ⊤ := by
  rw [local_classification H hz ξ₀ hr α hc hh]
  exact ⟨fun he => top_unique (fun f _ => he f fun _ _ e => congrArg f (hi e)),
    fun hd f _ => by simp [hd]⟩

include H in
theorem event_classification {ι : Type*} {w : ι → Jet}
    (hw : ∀ i, w i ∈ Multi.common F) (o : ι → Ω)
    (hpos : ∀ i ξ, 0 < timeForm (F (o i)) (w i) ((F ξ).n (w i)))
    (hc : NormalCommute D F) (hh : h ≠ 0) :
    (∀ i, SixCurves α (w i) (o i)) ↔ ∀ f : C(Ω,ℝ),
      (∀ ξ η, (∀ i, (F ξ).g (w i).1 = (F η).g (w i).1) → f ξ = f η) → f ∈ D.sharp := by
  rw [← sixBands_iff_family D H hw o hpos]
  exact forall_congr' fun i => six_curves_iff H (hw i) (o i) (hpos i) α hc hh

include H hz hr in
theorem all_oblique (hc : NormalCommute D F) (hh : h ≠ 0)
    (htest : SixCurves α z ξ₀) (hl : l ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : E, (α l).test (slant z ((F ξ₀).n z) l t)
      (l.comp (pull (F ξ₀) z)) v = 0 := by
  have hb := (six_curves_iff H hz ξ₀ hr α hc hh).mp htest
  obtain ⟨h₁,h₂,h₃⟩ := sharp_all_directions D H hz ξ₀ hr hb hl
  exact (geometry_law_iff H hz ξ₀ hr hl (α _) hh).mp
    (Band.law_of_sharp D _ h₁ h₂ h₃)
#print axioms local_classification
#print axioms launch_separating
#print axioms event_classification
#print axioms all_oblique

end Endpoint

end ADM.Slice
