import SliceSpanBase
import SliceDeform
import SliceMixed

/-! # A smooth lapse and shift for every smooth surface velocity -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

def lapseOf (f : Frame) (E U : Surface) (x : X) : ℝ :=
  (f.coefficients (jet E x) (U x)).1

def shiftOf (f : Frame) (E U : Surface) (x : X) : X :=
  (f.coefficients (jet E x) (U x)).2

variable {f : Frame} {E U : Surface} {x : X}

theorem deform_span (hz : jet E x ∈ f.dom) (U : Surface) :
    deform f (lapseOf f E U) (shiftOf f E U) E x = U x :=
  f.spanMap_coefficients hz (U x)

/-- The same coefficients recover the velocity as a germ, even if the
immersion is only known to be in this frame patch at x. -/
theorem deform_span_near (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom) (U : Surface) :
    deform f (lapseOf f E U) (shiftOf f E U) E =ᶠ[𝓝 x] U := by
  have hj : ContDiffAt ℝ ∞ (jet E) x := he.prodMk (he.fderiv_right (by simp))
  filter_upwards [hj.continuousAt.eventually (f.isOpen.eventually_mem hz)] with y hy
  exact deform_span hy U

theorem deform_span_iff (hz : jet E x ∈ f.dom) (U : Surface) (N : X → ℝ) (S : X → X) :
    deform f N S E x = U x ↔ N x = lapseOf f E U x ∧ S x = shiftOf f E U x := by
  constructor
  · intro he
    have hc := (f.coefficients_iff hz (U x) (N x,S x)).mpr he.symm
    exact ⟨congrArg Prod.fst hc.symm,congrArg Prod.snd hc.symm⟩
  · rintro ⟨hn,hs⟩
    rw [deform,hn,hs]
    exact deform_span hz U

private theorem smooth_coefficients (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun y => f.coefficients (jet E y) (U y)) x := by
  have hj : ContDiffAt ℝ ∞ (jet E) x := he.prodMk (he.fderiv_right (by simp))
  exact ((f.coefficients_smooth hz).comp x hj).clm_apply hu

theorem lapseOf_smooth (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hu : ContDiffAt ℝ ∞ U x) : ContDiffAt ℝ ∞ (lapseOf f E U) x :=
  (smooth_coefficients he hz hu).fst

theorem shiftOf_smooth (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hu : ContDiffAt ℝ ∞ U x) : ContDiffAt ℝ ∞ (shiftOf f E U) x :=
  (smooth_coefficients he hz hu).snd

/-- If the whole surface stays in the patch, the representation by smooth
smearings holds as an equality of velocity fields. -/
theorem smooth_deform_span (he : ContDiff ℝ ∞ E) (hz : ∀ x, jet E x ∈ f.dom)
    (hu : ContDiff ℝ ∞ U) :
    ∃ (N : X → ℝ) (S : X → X), ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ S ∧ deform f N S E = U :=
  ⟨lapseOf f E U,shiftOf f E U,
    contDiff_iff_contDiffAt.mpr fun y => lapseOf_smooth he.contDiffAt (hz y) hu.contDiffAt,
    contDiff_iff_contDiffAt.mpr fun y => shiftOf_smooth he.contDiffAt (hz y) hu.contDiffAt,
    funext fun y => deform_span (hz y) U⟩

section Parameter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y W : P → Surface} {p : P}

/-- The coefficients depend jointly smoothly on parameters and the spatial
point. No choice of a function-space norm on surfaces is involved. -/
theorem coefficients_plot (he : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hz : jet (Y p) x ∈ f.dom) (hu : ContDiffAt ℝ ∞ (Function.uncurry W) (p,x)) :
    ContDiffAt ℝ ∞ (fun a : P × X => f.coefficients (jet (Y a.1) a.2) (W a.1 a.2)) (p,x) := by
  have hj : ContDiffAt ℝ ∞ (fun a : P × X => jet (Y a.1) a.2) (p,x) :=
    he.prodMk (smooth_fderiv he)
  exact ((f.coefficients_smooth hz).comp (p,x) hj).clm_apply hu

theorem lapseOf_plot (he : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hz : jet (Y p) x ∈ f.dom) (hu : ContDiffAt ℝ ∞ (Function.uncurry W) (p,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun q => lapseOf f (Y q) (W q))) (p,x) :=
  (coefficients_plot he hz hu).fst

theorem shiftOf_plot (he : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hz : jet (Y p) x ∈ f.dom) (hu : ContDiffAt ℝ ∞ (Function.uncurry W) (p,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun q => shiftOf f (Y q) (W q))) (p,x) :=
  (coefficients_plot he hz hu).snd

end Parameter

#print axioms deform_span
#print axioms deform_span_near
#print axioms deform_span_iff
#print axioms lapseOf_smooth
#print axioms shiftOf_smooth
#print axioms smooth_deform_span
#print axioms lapseOf_plot
#print axioms shiftOf_plot
end ADM.Slice
