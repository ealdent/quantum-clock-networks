import SliceDirectCoord
import SliceDirectBracket

/-! # The raised shift is first order on the lifted coordinate domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}


open Symbol
theorem first_of_fibers {f : Frame} (D : Core f S) (L P Q : ↥D.algebra)
    (hf : ∀ r, FirstOrder (L.val r) (P.val r) (Q.val r)) :
    FirstOrder (D.act L) (D.act P) (D.act Q) := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := D.rep_surjective w
  simp only [br,LinearMap.sub_apply,Module.End.mul_apply,map_sub,D.act_rep]
  rw [← map_sub,← map_sub,← map_sub,LinearMap.zero_apply,← D.rep.map_zero]
  apply congrArg D.rep
  apply Subtype.ext
  funext r
  have he := LinearMap.congr_fun (hf r) (z.val r)
  simp only [br,LinearMap.sub_apply,Module.End.mul_apply,map_sub] at he
  exact he

theorem raised_first (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) (A : Surface)
    {y : X} (hx : x ∈ S) (hy : y ∈ S) (l k : V →L[ℝ] ℝ) :
    FirstOrder (raised b h hn hb hm hc)
      (Symbol.mult (stable b A hx l)) (Symbol.mult (stable b A hy k)) := by
  rw [mult,mult]
  refine first_of_fibers (bundleCore b S) (rhs b h hn hb hm hc)
    (coordField b A hx l) (coordField b A hy k) ?_
  intro r
  let hd := Bundle.move (Direction.compose (b.chart r) hn hb hm hc)
  change FirstOrder ((Complex.I * (h:ℂ)) • generator ℂ h hd)
    (Symbol.mult (stable_coord b.patch ℂ A hx l)) (Symbol.mult (stable_coord b.patch ℂ A hy k))
  rw [generator,smul_smul]
  exact first_order ℂ _ _ A hx l (stable_coord b.patch ℂ A hy k)
#print axioms first_of_fibers
#print axioms raised_first

end Direct

end ADM.Slice
