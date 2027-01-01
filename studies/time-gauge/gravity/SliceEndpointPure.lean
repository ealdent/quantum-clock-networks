import SliceEndpointRate

/-! # Continuous scalar readings on a band reduce to one set of roots -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


def Band.Respects (f : C(Ω,ℝ)) : Prop :=
  ∀ ξ η, p.r ξ = p.r η → p.a ξ = p.a η → p.b ξ = p.b η → f ξ = f η

theorem Mean.pure (hl : p.Law m.avg) {ξ : Ω} (hξ : ξ ∈ m.support)
    {f : C(Ω,ℝ)} (hf : p.Respects f) : m.avg f = f ξ := by
  apply m.eval
  intro η hη
  obtain ⟨ha,hb⟩ := m.endpoints p hl hη hξ
  exact hf η ξ ((m.rate p hl hη).trans (m.rate p hl hξ).symm) ha hb

theorem Mean.cubic (hl : p.Law m.avg) :
    m.avg p.r * m.avg (p.r*p.widthSq) *
      m.avg (p.r*p.widthSq*((4:ℝ) • (p.mid*p.mid)+p.widthSq)) =
    4*(m.avg p.r*(m.avg (p.r*p.widthSq*p.mid)*m.avg (p.r*p.widthSq*p.mid))) +
      m.avg (p.r*p.widthSq)^3 := by
  obtain ⟨ξ,hξ⟩ := m.nonempty
  have ha : p.Respects p.r := fun _ _ e _ _ => e
  have hb : p.Respects (p.r*p.widthSq) := by
    intro i j e h k
    simp only [ContinuousMap.mul_apply,Band.widthSq,ContinuousMap.coe_mk,e,h,k]
  have hc : p.Respects (p.r*p.widthSq*p.mid) := by
    intro i j e h k
    simp only [ContinuousMap.mul_apply,Band.widthSq,Band.mid,ContinuousMap.coe_mk,e,h,k]
  have hd : p.Respects (p.r*p.widthSq*((4:ℝ) • (p.mid*p.mid)+p.widthSq)) := by
    intro i j e h k
    simp only [ContinuousMap.mul_apply,Band.widthSq,Band.mid,ContinuousMap.coe_mk,
      ContinuousMap.smul_apply,ContinuousMap.add_apply,e,h,k]
  rw [m.pure p hl hξ ha,m.pure p hl hξ hb,m.pure p hl hξ hc,m.pure p hl hξ hd]
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  ring
#print axioms Mean.pure
#print axioms Mean.cubic

end Endpoint

end ADM.Slice
