import SliceContinuousActsBracket

/-! # Exact identity for the commutator of a continuous family on a single tilted jet -/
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
def Tilt.u (r : Tilt Ω) : C(Ω,ℝ) :=
  ⟨fun ξ => r.w ξ / r.f ξ,r.w.continuous.div r.f.continuous fun ξ => (r.pos ξ).ne'⟩

omit [CompactSpace Ω] in
theorem Tilt.mul_u (r : Tilt Ω) : r.f*r.u = r.w := by
  ext ξ
  exact mul_div_cancel₀ _ (r.pos ξ).ne'

omit [CompactSpace Ω] in
theorem Tilt.scale_u (r : Tilt Ω) : (-(r.t^2)) • r.u = r.g := by
  exact ContinuousMap.ext fun ξ => (r.g_eq ξ).symm

theorem Readout.scaled_defect (D : Readout Ω E) (r : Tilt Ω) :
    D.defect r.f r.g = (-(r.t^2)) • D.defect r.f r.u := by
  rw [← r.scale_u]
  simp only [Readout.defect,map_smul,mul_smul_comm,smul_sub]

omit [CompactSpace Ω] in
theorem Tilt.Realizes.mixed_row (hr : r.Realizes F z e l)
    (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x) (η ξ : Ω) :
    μ (fderiv ℝ (F ξ).n (slant z e l r.t)
      (0,l.smulRight ((F η).n (slant z e l r.t)))) = r.f η * r.u ξ := by
  rw [Sample.Binary.mixed_normal (hr.admissible ξ),hm]
  exact hr.cross η ξ

theorem Acts.tilt (α : Acts F D l h B 𝒟 K L R) (H : SmoothFamily F)
    (hr : r.Realizes F z e l) (hm : ∀ x, μ ((slant z e l r.t).2 x) = l x) (v : E) :
    r.t^2 • α.test (slant z e l r.t) μ v = (h:ℂ)^2 • D.defect r.f r.g v := by
  have hw : ∀ ξ, μ ((slant z e l r.t).2 ((F ξ).up (slant z e l r.t) l)) =
      (r.f*r.u) ξ := by
    intro ξ
    rw [hm,r.mul_u,hr.raised]
  rw [α.bracket H hr.admissible (hr.mixed_row hm) hw v,D.scaled_defect,
    ContinuousLinearMap.smul_apply,neg_smul,neg_smul,smul_neg,smul_neg,smul_comm]
#print axioms Tilt.mul_u
#print axioms Tilt.scale_u
#print axioms Readout.scaled_defect
#print axioms Tilt.Realizes.mixed_row
#print axioms Acts.tilt

end ContinuousMeter

end ADM.Slice
