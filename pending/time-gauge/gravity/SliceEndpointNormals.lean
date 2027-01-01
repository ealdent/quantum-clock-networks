import SliceEndpointRigidity
import SliceEndpointReconstruct

/-! # The six oblique directions measure sharpness of the entire marked metric -/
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


def normalFamily (F : Ω → Frame) : Set C(Ω,ℝ) :=
  {f | ∃ z ∈ Multi.common F, ∃ μ : V →L[ℝ] ℝ, f = N F μ z}

def NormalCommute (D : Readout Ω E) (F : Ω → Frame) : Prop :=
  ∀ z ∈ Multi.common F, ∀ z' ∈ Multi.common F, ∀ μ ν : V →L[ℝ] ℝ,
    Commute (D.avg (N F μ z)) (D.avg (N F ν z'))

theorem NormalCommute.on_family (hc : NormalCommute D F) :
    ∀ f ∈ normalFamily F, ∀ g ∈ normalFamily F, Commute (D.avg f) (D.avg g) := by
  rintro _ ⟨z,hz,μ,rfl⟩ _ ⟨y,hy,ν,rfl⟩
  exact hc z hz y hy μ ν

theorem measured_normals (hl : l ≠ 0) :
    (geometry H hz ξ₀ hr hl).NormalReadings (normalFamily F) := by
  filter_upwards [geometry_exists H hz ξ₀ hr hl] with t ht
  obtain ⟨X,Y,Z,hx,he⟩ := ht
  exact ⟨X,Y,Z,hx,_,he.patch,_,he.reading H⟩

def SixCurves (z : Jet) (ξ₀ : Ω) : Prop :=
  ∀ i j : Fin 3, i ≤ j → ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : E,
    (α (ray i j)).test (slant z ((F ξ₀).n z) (ray i j) t)
      ((ray i j).comp (pull (F ξ₀) z)) v = 0

include H hz hr in
theorem six_curves_iff (hc : NormalCommute D F) (hh : h ≠ 0) :
    SixCurves α z ξ₀ ↔ SixBands D H hz ξ₀ hr := by
  have hi (i j : Fin 3) := (geometry_law_iff H hz ξ₀ hr (ray_ne i j) (α _) hh).symm.trans
    (Band.law_iff D (normalFamily F) _ hc.on_family (measured_normals H hz ξ₀ hr (ray_ne i j)))
  exact ⟨fun ht i j hij => (hi i j).mp (ht i j hij),
    fun hv i j hij => (hi i j).mpr (hv i j hij)⟩
#print axioms NormalCommute.on_family
#print axioms measured_normals
#print axioms six_curves_iff

end Endpoint

end ADM.Slice
