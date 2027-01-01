import SliceContinuousActsError
import SliceContinuousActsWindow
import SliceContinuousAlgebra

/-! # One actual commutator test detects exactly the sharpness of its metric reading -/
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

theorem Readout.mixed_iff (D : Readout Ω E) (r : Tilt Ω) (ha : r.a ≤ 1) :
    D.defect r.f r.g = 0 ↔ r.m ∈ D.sharp := by
  constructor
  · intro hd
    exact D.mem_sharp.mpr fun p =>
      (D.metric_sharp r ha (sub_eq_zero.mp hd) p).1
  · intro hm
    have hf : r.f ∈ D.sharp := by
      apply D.sharp_iff_indistinguishable.mpr
      intro ξ η he
      have hs : (r.f ξ)^2 = (r.f η)^2 := by rw [r.square,r.square,he r.m hm]
      exact (sq_eq_sq₀ (r.pos ξ).le (r.pos η).le).mp hs
    exact sub_eq_zero.mpr (D.mem_sharp.mp hf r.g)

theorem Acts.exact_iff (α : Acts F D l h B 𝒟 K L R) (H : SmoothFamily F)
    (hr : r.Realizes F z e l) (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x)
    (hh : h ≠ 0) (ha : r.a ≤ 1) :
    (∀ v, α.test (slant z e l r.t) μ v = 0) ↔ r.m ∈ D.sharp := by
  rw [← D.mixed_iff r ha]
  simpa using α.tolerance_iff H hr hm hh (le_refl (0:ℝ))

theorem Acts.separating (α : Acts F D l h B 𝒟 K L R) (H : SmoothFamily F)
    (hr : r.Realizes F z e l) (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x)
    (hh : h ≠ 0) (ξ₀ : Ω) (hi : Function.Injective r.m) :
    (∀ v, α.test (slant z e l r.t) μ v = 0) ↔ D.sharp = ⊤ := by
  rw [α.exact_iff H hr hm hh ((r.range ξ₀).1.trans (r.le_one ξ₀))]
  constructor
  · intro hd
    exact D.sharp_of_separates fun ξ η hne => ⟨r.m,hd,fun hc => hne (hi hc)⟩
  · intro hd
    simp [hd]
#print axioms Readout.mixed_iff
#print axioms Acts.exact_iff
#print axioms Acts.separating

end ContinuousMeter

end ADM.Slice
