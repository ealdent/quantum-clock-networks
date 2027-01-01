import SliceConeSpanChord
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Global admissibility of small periodic height graphs -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω : Type} {F : Ω → Frame} {b : ℝ} {f : X → ℝ}

/-- The full first jet differs only in the temporal component of the value
and the temporal component of the tangent map. -/
theorem graph_increment {x : X} (hd : DifferentiableAt ℝ f x) (b : ℝ) :
    jet (slopeGraph f) x =
      jet (horizontal b) x + ((f x - b,0), (fderiv ℝ f x).prod (0 : X →L[ℝ] X)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change f x = b + (f x - b)
    ring
  · exact (add_zero x).symm
  change fderiv ℝ (fun z => (f z,id z)) x =
    fderiv ℝ (horizontal b) x + (fderiv ℝ f x).prod (0 : X →L[ℝ] X)
  rw [(hd.hasFDerivAt.prodMk (hasFDerivAt_id x)).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.add_apply,horizontal_space]
  simp

theorem graph_lower (f : X → ℝ) : Lower (slopeGraph f) := by
  refine ⟨1,zero_lt_one,fun x y => ?_⟩
  rw [one_mul,Prod.norm_def]
  exact le_max_right _ _

theorem graph_at_flat {x : X} (hd : DifferentiableAt ℝ f x) (h : f x = b)
    (hs : ∀ v, fderiv ℝ f x v = dotProduct (0:X) v) :
    jet (slopeGraph f) x = jet (horizontal b) x := by
  have hz : fderiv ℝ f x = 0 := ContinuousLinearMap.ext fun v =>
    (hs v).trans (zero_dotProduct _)
  rw [graph_increment hd b,h,hz,sub_self]
  exact add_zero _

/-- Uniform height and slope control suffices on the entire spatial cover.
No separate injectivity margin is needed for a graph. -/
theorem EU.of_height {r : ℝ} (hr : 0 < r)
    (hm : ∀ p : X, ∀ Z : Jet, ‖Z‖ < r → jet (horizontal b) p + Z ∈ Multi.common F)
    (hs : ContDiff ℝ ∞ f) (hp : periodic f)
    (hb : ∀ z, |f z - b| < r ∧ ‖fderiv ℝ f z‖ < r) :
    slopeGraph f ∈ EU F spatial := by
  refine ⟨⟨hs.prodMk contDiff_id,?_,?_⟩,graph_lower f⟩
  · intro i z
    exact Prod.ext ((hp i z).trans (add_zero _).symm) rfl
  · intro z
    rw [graph_increment (hs.differentiable (by simp) z) b]
    apply hm
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,ContinuousLinearMap.opNorm_prod,
      Prod.norm_def,norm_zero,norm_zero]
    exact max_lt (max_lt (hb z).1 hr) (max_lt (hb z).2 hr)

#print axioms graph_increment
#print axioms graph_lower
#print axioms graph_at_flat
#print axioms EU.of_height

end ADM.Slice.LocalAction.Torus
