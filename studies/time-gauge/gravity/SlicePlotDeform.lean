import SlicePlotRegular
import SliceSpan

/-! # Deformation fields and velocity germs on plot neighborhoods -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped ContDiff Topology
set_option maxHeartbeats 700000

variable {f : Frame} {S : Finset X} {E U : Surface} {N : X → ℝ} {W : X → X}

theorem Good.lapseOf (h : Good f S E) (hu : Regular S V U) :
    Regular S ℝ (ADM.Slice.lapseOf f E U) := by
  intro y hy
  filter_upwards [h y hy, hu y hy] with x hx hux
  exact lapseOf_smooth hx.1 hx.2 hux

theorem Good.shiftOf (h : Good f S E) (hu : Regular S V U) :
    Regular S X (ADM.Slice.shiftOf f E U) := by
  intro y hy
  filter_upwards [h y hy, hu y hy] with x hx hux
  exact shiftOf_smooth hx.1 hx.2 hux

theorem Good.span (h : Good f S E) (U : Surface) {x : X} (hx : x ∈ S) :
    deform f (ADM.Slice.lapseOf f E U) (ADM.Slice.shiftOf f E U) E =ᶠ[𝓝 x] U :=
  (h x hx).mono fun _ hy => deform_span hy.2 U

theorem Plot.deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → Surface} {p : P} (h : Plot S Y p) (hg : Good f S (Y p))
    (hn : Regular S ℝ N) (hw : Regular S X W) :
    Plot S (ADM.Slice.deform f N W ∘ Y) p := by
  intro y hy
  have ht : Tendsto Prod.snd (𝓝 (p,y)) (𝓝 y) := continuousAt_snd
  filter_upwards [h y hy, h.admissible hg hy, ht.eventually (hn y hy),
    ht.eventually (hw y hy)] with r hr hdom hN hW
  have hj : ContDiffAt ℝ ∞ (fun q : P × X => jet (Y q.1) q.2) r :=
    hr.prodMk (smooth_fderiv hr)
  exact ((hN.comp r contDiffAt_snd).smul ((f.smoothAt hdom).comp r hj)).add
    ((smooth_fderiv hr).clm_apply (hW.comp r contDiffAt_snd))

theorem Good.deform (h : Good f S E) (hn : Regular S ℝ N) (hw : Regular S X W) :
    Regular S V (ADM.Slice.deform f N W E) :=
  ((Plot.const (0 : ℝ) h.regular).deform h hn hw).regular

variable {Y Z : ℝ → Surface} {p : ℝ} {x : X}

/-- The spatial velocity is itself smooth in a neighborhood of every selected label. -/
theorem Plot.velocity (h : Plot S Y p) :
    Regular S V (fun y => deriv (fun r => Y r y) p) := by
  intro y hy
  filter_upwards [h.along hy] with z hz
  have hf : ContDiffAt ℝ ∞ (Function.uncurry (fun x r => Y r x)) (z,p) :=
    hz.comp (z,p) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact smooth_deriv_param hf

/-- The time derivative of the spatial first jet is the first jet of the time derivative.
The equality for its linear-map component uses symmetry of the joint Hessian. -/
theorem jet_deriv (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x)) :
    HasDerivAt (fun r => jet (Y r) x) (jet (fun y => deriv (fun r => Y r y) p) x) p := by
  have hy : ContDiffAt ℝ ∞ (fun r => Y r x) p :=
    h.comp p (contDiffAt_id.prodMk contDiffAt_const)
  have hd := ((smooth_fderiv_param h).differentiableAt (by simp)).hasDerivAt
  rw [mixed h] at hd
  exact ((hy.differentiableAt (by simp)).hasDerivAt).prodMk hd

#print axioms Good.lapseOf
#print axioms Good.shiftOf
#print axioms Good.span
#print axioms Plot.deform
#print axioms Plot.velocity
#print axioms jet_deriv

end ADM.Slice
