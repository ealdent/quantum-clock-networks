import SliceContinuousAlgebraImage
import SliceContinuousUniform

/-! # The closed sharp algebra in a fixed operator commutant -/
noncomputable section
namespace ADM.Slice.Events
open Pair ContinuousMeter Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {D : Readout Ω E} {z w : Jet} {B : Op E}

/-- The reading can depend on the entire ambient metric and on the signed
normal at the specified jet. It has no assumed formula in terms of this data. -/
def LocalAt (F : Ω → Frame) (z : Jet) (f : C(Ω,ℝ)) : Prop :=
  ∀ ξ η, ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) → f ξ = f η

def SharpAt (D : Readout Ω E) (F : Ω → Frame) (z : Jet) : Prop :=
  ∀ f : C(Ω,ℝ), LocalAt F z f → f ∈ D.sharp

/-- We require no multiplicativity outside the sharp algebra. -/
def central (D : Readout Ω E) (B : Op E) : Subalgebra ℝ C(Ω,ℝ) where
  carrier := {f | f ∈ D.sharp ∧ Commute B (D.avg f)}
  add_mem' := by
    intro f g hf hg
    refine ⟨D.sharp.add_mem hf.1 hg.1,?_⟩
    rw [map_add]
    exact hf.2.add_right hg.2
  mul_mem' := by
    intro f g hf hg
    refine ⟨D.sharp.mul_mem hf.1 hg.1,?_⟩
    rw [D.mem_sharp.mp hf.1]
    exact hf.2.mul_right hg.2
  algebraMap_mem' := by
    intro r
    refine ⟨D.sharp.algebraMap_mem r,?_⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,D.one]
    exact (Commute.one_right _).smul_right _

theorem central_closed (D : Readout Ω E) (B : Op E) :
    IsClosed (central D B : Set C(Ω,ℝ)) :=
  D.sharp_closed.inter (isClosed_eq (continuous_const.mul D.avg.continuous)
    (D.avg.continuous.mul continuous_const))

/-- Real Stone-Weierstrass on the compact image of the subalgebra's evaluation
map. This allows coincident labels and does not require a Hausdorff parameter space. -/
theorem closed_fibers (A : Subalgebra ℝ C(Ω,ℝ)) (hA : IsClosed (A : Set C(Ω,ℝ)))
    {f : C(Ω,ℝ)} (hf : ∀ x y : Ω, (∀ g ∈ A, g x = g y) → f x = f y) : f ∈ A := by
  let p : Ω → ↥A → ℝ := fun x g => g.val x
  have hc : Continuous p := continuous_pi fun g => g.val.continuous
  let K := Set.range p
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let π : C(Ω,K) := ⟨Set.rangeFactorization p,hc.rangeFactorization⟩
  have hq : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous Set.rangeFactorization_surjective
  have he : Function.FactorsThrough f π := by
    intro x y hxy
    exact hf x y fun g hg => congrFun (congrArg Subtype.val hxy) ⟨g,hg⟩
  let L := ContinuousMap.compRightAlgHom ℝ ℝ π
  let S := A.comap L
  have hs : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (Subtype.ext (funext h))
    let g : C(K,ℝ) := ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩
    have hg : g ∈ S := i.property
    exact ⟨_,⟨g,hg,rfl⟩,hi⟩
  have hS : IsClosed (S : Set C(K,ℝ)) :=
    hA.preimage (ContinuousMap.compRightAlgHom_continuous ℝ ℝ π)
  have ht : S = ⊤ :=
    (show S.topologicalClosure = S from SetLike.ext' hS.closure_eq).symm.trans
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S hs)
  have hm : hq.lift f he ∈ S := by rw [ht]; exact Algebra.mem_top
  change (hq.lift f he).comp π ∈ A at hm
  rwa [hq.lift_comp] at hm

#print axioms central_closed
#print axioms closed_fibers
end ADM.Slice.Events
