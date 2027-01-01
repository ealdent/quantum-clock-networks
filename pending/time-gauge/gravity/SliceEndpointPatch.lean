import SliceEndpointClassification

/-! # An exact patch criterion including the spatial commutator condition -/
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


/-- Two labels define the same geometry throughout the spacetime region
sampled by the common spacelike patch. Markings are held fixed. -/
def SameMetric (F : Ω → Frame) (ξ η : Ω) : Prop :=
  ∀ z ∈ Multi.common F, (F ξ).g z.1 = (F η).g z.1

def SharpMetric (D : Readout Ω E) (F : Ω → Frame) : Prop :=
  ∀ f : C(Ω,ℝ), (∀ ξ η, SameMetric F ξ η → f ξ = f η) → f ∈ D.sharp

variable (o : ↥(Multi.common F) → Ω)
  (ho : ∀ u : ↥(Multi.common F), ∀ ξ, 0 < timeForm (F (o u)) u ((F ξ).n u))

include H ho in
theorem SharpMetric.normal (hm : SharpMetric D F) {y : Jet} (hy : y ∈ Multi.common F)
    (μ : V →L[ℝ] ℝ) : N F μ y ∈ D.sharp := by
  apply hm
  intro ξ η he
  rw [H.N_apply μ hy,H.N_apply μ hy]
  exact congrArg μ (normal_of_metric (hy ξ) (hy η) (he y hy)
    (ho ⟨y,hy⟩ ξ) (ho ⟨y,hy⟩ η))

include H ho in
theorem SharpMetric.commute (hm : SharpMetric D F) : NormalCommute D F :=
  fun _ hy _ _ μ _ => D.commute
    (D.mem_sharp_iff.mp (hm.normal H o ho hy μ)) _

include H ho in
theorem patch_iff (hh : h ≠ 0) :
    (NormalCommute D F ∧ ∀ u : ↥(Multi.common F), SixCurves α u (o u)) ↔
    SharpMetric D F := by
  have eqv (hc : NormalCommute D F) :=
    event_classification H α (w:=fun u : ↥(Multi.common F) => u.val)
      (fun u => u.property) o ho hc hh
  constructor
  · rintro ⟨hc,hs⟩ f hf
    exact (eqv hc).mp hs f fun ξ η he => hf ξ η fun y hy => he ⟨y,hy⟩
  · intro hm
    have hc := hm.commute H o ho
    refine ⟨hc,(eqv hc).mpr ?_⟩
    exact fun f hf => hm f fun ξ η he => hf ξ η fun u => he u u.property

include H ho in
theorem patch_separating (hh : h ≠ 0) (hi : ∀ ξ η, SameMetric F ξ η → ξ = η) :
    (NormalCommute D F ∧ ∀ u : ↥(Multi.common F), SixCurves α u (o u)) ↔
    D.sharp = ⊤ := by
  rw [patch_iff H α o ho hh]
  refine ⟨fun hm => top_unique fun f _ => hm f ?_,fun hd f _ => by simp [hd]⟩
  exact fun ξ η he => congrArg f (hi ξ η he)
#print axioms SharpMetric.normal
#print axioms SharpMetric.commute
#print axioms patch_iff
#print axioms patch_separating

end Endpoint

end ADM.Slice
