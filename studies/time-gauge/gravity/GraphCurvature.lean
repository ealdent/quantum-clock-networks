import GraphCurvatureApprox
import GraphCurvatureMarks

/-! # Adjoint and product domains from local sampling and Fourier estimates

For the graph model the input x is V_M and y is V_N V_M. The analytic
hypotheses are instantiated in GraphCurvature.md, outside Lean.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]

section Adjoint
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Positions D E) (H : s.Operator)

/-- The operator before graph closure, with exactly the original test range. -/
def onTests : LinearPMap ℂ E E := ⟨LinearMap.range s.J,H⟩

theorem accepts_iff_adjoint [CompleteSpace E] (x : E) :
    s.Accepts H x ↔ x ∈ (onTests s H).adjoint.domain := by
  constructor
  · rintro ⟨y,hy⟩
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨y,?_⟩
    rintro ⟨_,b,rfl⟩
    exact (hy b).symm
  · intro hx
    have hd : Dense ((onTests s H).domain : Set E) := s.total
    let v : (onTests s H).adjoint.domain := ⟨x,hx⟩
    exact ⟨(onTests s H).adjoint v,fun b =>
      (LinearPMap.adjoint_isFormalAdjoint hd v (s.insertion b)).symm⟩

end Adjoint

variable {Ω X C : Type} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace X]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {q : Tensor D} {W : s.Potential} {H : s.Operator} {x y : Lp ℂ 2 μ}
    {κ : ℂ} {N M : X → ℂ}

/-- Both the sampling and the Fourier tests use the very same derivative d.
The locality hypothesis is only on individual smeared generators. -/
structure Criterion (s : Positions D (Lp ℂ 2 μ)) (q : Tensor D) (W : s.Potential)
    (x y : Lp ℂ 2 μ) (d : D → Lp ℂ 2 μ) (C : Type) (κ : ℂ) (N M : X → ℂ) where
  samples : Sampling s q W x y d
  survey : Survey s d C κ N M
  locality : (∀ t, N t * M t = 0) → ∀ a ∈ samples.S, ∀ b, q.G a b = 0

namespace Criterion
variable [IsProbabilityMeasure μ] (w : Criterion s q W x y d C κ N M)
    (h : s.Develops q W H)
include w h

theorem accepts : s.Accepts H x ↔ ∀ t, N t * M t = 0 := by
  refine ⟨w.survey.necessary w.samples.variation h,fun hz => ?_⟩
  have hg := w.samples.graph h (w.locality hz)
  exact ⟨y,fun b => (s.weak_graph h hg b).symm⟩

theorem adjoint : x ∈ (onTests s H).adjoint.domain ↔ ∀ t, N t * M t = 0 := by
  rw [←accepts_iff_adjoint,w.accepts h]

theorem minimal (z : Lp ℂ 2 μ) :
    (x,z) ∈ s.closedGraph H ↔ (∀ t, N t * M t = 0) ∧ z = y := by
  constructor
  · intro hz
    have he := (w.accepts h).mp ⟨z,fun b => (s.weak_graph h hz b).symm⟩
    exact ⟨he,s.single h hz (w.samples.graph h (w.locality he))⟩
  · rintro ⟨he,rfl⟩
    exact w.samples.graph h (w.locality he)

theorem extension (A : LinearPMap ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)) (ha : A.IsFormalAdjoint A)
    (hg : s.closedGraph H ⊆ A.graph) (z : Lp ℂ 2 μ) :
    (x,z) ∈ A.graph ↔ (∀ t, N t * M t = 0) ∧ z = y := by
  constructor
  · intro hz
    have he := (w.accepts h).mp
      (s.accepts_extension A ha hg (LinearPMap.mem_domain_of_mem_graph hz))
    exact ⟨he,A.mem_graph_snd_inj hz (hg (w.samples.graph h (w.locality he))) rfl⟩
  · exact fun he => hg ((w.minimal h z).mpr he)

end Criterion

/-- Graph formulation of the product A B on the constant. B needs only
to extend the inner action. No invariance of a common domain is assumed. -/
theorem Criterion.product [IsProbabilityMeasure μ] {q' : Tensor D} {W' : s.Potential}
    {H' : s.Operator} (w : Criterion s q W (W'.V 1) y d C κ N M)
    (h : s.Develops q W H) (h' : s.Develops q' W' H')
    (A B : LinearPMap ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)) (ha : IsSelfAdjoint A)
    (hg : s.closedGraph H ⊆ A.graph) (hg' : s.closedGraph H' ⊆ B.graph) (z : Lp ℂ 2 μ) :
    (∃ v, (s.J 1,v) ∈ B.graph ∧ (v,z) ∈ A.graph) ↔
      (∀ t, N t * M t = 0) ∧ z = y := by
  have he : (s.J 1,W'.V 1) ∈ B.graph := by
    rw [←Positions.Develops.constant s q' W' h']
    exact hg' (subset_closure ⟨s.insertion 1,rfl⟩)
  have ht := LinearPMap.adjoint_isFormalAdjoint ha.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp ha] at ht
  rw [←w.extension h A ht hg]
  constructor
  · rintro ⟨v,hv,hz⟩
    rw [←B.mem_graph_snd_inj hv he rfl]
    exact hz
  · exact fun hz => ⟨_,he,hz⟩

#print axioms accepts_iff_adjoint
#print axioms Criterion.accepts
#print axioms Criterion.adjoint
#print axioms Criterion.minimal
#print axioms Criterion.extension
#print axioms Criterion.product
end ADM.GraphKinematics.Curvature
