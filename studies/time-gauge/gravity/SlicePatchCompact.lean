import SlicePatchContinuous
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Weak continuity of the point field suffices even on a nonseparable Hilbert space -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

namespace PatchAt
/-- A weakly continuous image of the marked box is contained in a separable
closed linear subspace, obtained from the images of a countable dense set. -/
theorem vector_measurable {v : X → E}
    (hc : ∀ u : E, ContinuousOn (fun x => ⟪u,v x⟫_ℂ) slopeBox) :
    AEStronglyMeasurable v cell := by
  classical
  have hx0 : (0 : X) ∈ slopeBox := by
    refine ⟨le_rfl,fun i => ?_⟩
    change (0 : ℝ) ≤ 2 * Real.pi
    positivity
  letI : Nonempty ↥slopeBox := ⟨⟨0,hx0⟩⟩
  let d := denseSeq ↥slopeBox
  let w (n : ℕ) := v (d n).val
  let L := Submodule.span ℂ (Set.range w)
  let K := L.topologicalClosure
  have hv (x : X) (hx : x ∈ slopeBox) : v x ∈ K := by
    change v x ∈ L.topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro u hu
    have he : (fun y : ↥slopeBox => ⟪u,v y.val⟫_ℂ) = fun _ => (0:ℂ) := by
      apply (denseRange_denseSeq ↥slopeBox).equalizer (hc u).restrict continuous_const
      funext n
      exact (L.mem_orthogonal' u).mp hu (w n)
        (Submodule.subset_span (Set.mem_range_self n))
    exact congrFun he ⟨x,hx⟩
  have hsep : IsSeparable (K : Set E) := by
    rw [show K = L.topologicalClosure from rfl,Submodule.topologicalClosure_coe]
    exact (Set.countable_range w).isSeparable.span.closure
  letI : SeparableSpace K := hsep.separableSpace
  letI : CompleteSpace K := L.isClosed_topologicalClosure.completeSpace_coe
  let V : X → K := fun x => if hx : x ∈ slopeBox then ⟨v x,hv x hx⟩ else 0
  have he : ∀ᵐ x ∂cell, (V x : E) = v x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet slopeBox from measurableSet_Icc)]
      with x hx
    simp only [V,dif_pos hx]
  have hV : AEStronglyMeasurable V cell := by
    apply WeakDensity.measurable_of_matrix
    intro u
    refine ((hc u.val).aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [he] with x hx
    exact congrArg (fun y : E => ⟪u.val,y⟫_ℂ) hx.symm
  exact (continuous_subtype_val.comp_aestronglyMeasurable hV).congr he

/-- Twice applying uniform boundedness controls all the operator norms
from scalar continuity on the compact cell. -/
theorem uniform_cap (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox) :
    ∃ C : ℝ, ∀ x ∈ slopeBox, ‖F x‖ ≤ C := by
  have hb (v : E) : ∃ C : ℝ, ∀ x : ↥slopeBox, ‖F x.val v‖ ≤ C := by
    have he (u : E) : ∃ C : ℝ, ∀ x : ↥slopeBox, ‖innerSL ℂ (F x.val v) u‖ ≤ C := by
      obtain ⟨C,hC⟩ := (show IsCompact slopeBox from isCompact_Icc).exists_bound_of_continuousOn
        (hc u v)
      refine ⟨C,fun x => ?_⟩
      change ‖⟪F x.val v,u⟫_ℂ‖ ≤ C
      rw [norm_inner_symm]
      exact hC _ x.property
    obtain ⟨C,hC⟩ := banach_steinhaus (g:=fun x : ↥slopeBox => innerSL ℂ (F x.val v)) he
    exact ⟨C,fun x => by simpa only [innerSL_apply_norm] using hC x⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=fun x : ↥slopeBox => F x.val) hb
  exact ⟨C,fun x hx => hC ⟨x,hx⟩⟩

/-- Every point, including the boundary, on any Hilbert space. -/
theorem pointwise (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t) :
    ∀ x ∈ slopeBox, ∀ t : ℝ, Commute (F x) (U t) := by
  obtain ⟨C,hC⟩ := uniform_cap hc
  have h : WeakDensity cell F (fun _ => C) :=
    WeakDensity.bounded (fun v => vector_measurable fun u => hc u v)
      ((ae_restrict_mem (show MeasurableSet slopeBox from measurableSet_Icc)).mono hC)
  exact pointwise_density hu hm h hc hs hA hp

#print axioms vector_measurable
#print axioms uniform_cap
#print axioms pointwise
end PatchAt
end ADM.Slice
