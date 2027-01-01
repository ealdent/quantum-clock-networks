import SliceDirectDomain

/-! # Coordinate stability of lifted sections -/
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

/-- The same centered multiplication on every branch preserves the core. -/
def coordField (b : Bundle) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    ↥(bundleCore b S).algebra := by
  refine ⟨fun _ => Symbol.mult (stable_coord b.patch ℂ A hx l),?_⟩
  apply stays
  intro T ht ψ
  have he : (fun r => Symbol.mult (stable_coord b.patch ℂ A hx l) (ht.tensor ψ r)) =
      (ht.coordinate A hx l).tensor ψ := by
    funext r
    rw [Symbolic.tensor,map_smul]
    apply Subtype.ext
    funext R
    change ψ r • (Symbol.coord id A x l R • T (b.p r) R) =
      ψ r • (reading A x l R • T (b.p r) R)
    rw [show Symbol.coord id A x l R = (reading A x l R : ℂ) from rfl,Complex.coe_smul]
  rw [he]
  exact Symbolic.in_core _ _

theorem coord_apply (b : Bundle) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ)
    (w : ↥(full b S)) (R : Surface) :
    ((bundleCore b S).act (coordField b A hx l) w).val R =
      Symbol.coord id A x l R • w.val R := by
  obtain ⟨z,rfl⟩ := (bundleCore b S).rep_surjective w
  apply Lp.ext
  filter_upwards [(bundleCore b S).act_ae (coordField b A hx l) z R,
    Lp.coeFn_smul (Symbol.coord id A x l R) (((bundleCore b S).rep z).val R),
    (bundleCore b S).rep_ae z R] with r h he hz
  rw [h,he,Pi.smul_apply,hz]
  rfl

theorem stable (b : Bundle) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbol.Stable (full b S) (Symbol.coord id A x l) := by
  intro w
  rw [← funext (coord_apply b A hx l w)]
  exact Subtype.property _

theorem mult (b : Bundle) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbol.mult (stable b A hx l) = (bundleCore b S).act (coordField b A hx l) := by
  exact LinearMap.ext fun w => Subtype.ext (funext (coord_apply b A hx l w)).symm
#print axioms coord_apply
#print axioms stable
#print axioms mult

end Direct

end ADM.Slice
