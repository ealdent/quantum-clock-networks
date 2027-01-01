import SliceAdmissibleMarks
import SliceAdmissibleTorusBase
import SliceContinuousRealizationSmooth

/-! # One-site marks on the invariant direct-integral domain -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000


variable (b : Bundle) (U : Set Surface) (h : ℝ)

theorem regular {P : X → ℝ} (S : Finset X) (hp : ContDiff ℝ ∞ P) : Regular S ℝ P :=
  fun _ _ => .of_forall fun _ => hp.contDiffAt

/-- Every smooth lapse acts on the same one-site space, regardless of periodicity. -/
theorem pointwise {P : X → ℝ} (hp : ContDiff ℝ ∞ P) :
    Acts U (frames b) (instrument b) P h 0 (full b site) (unitOp b h)
      (Direct.gen b h (regular site hp) (regular_zero site))
      (Direct.raised b h (regular_one site) (regular_zero site)
        (regular site hp) (regular_zero site)) where
  probe := mark_full b
  unit Ψ _ _ ha _ _ hd := by
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact gen_along h (regular_one site) (regular_zero site) Ψ (admissible_good ha) hd
  pulse Ψ _ _ ha _ _ hd :=
    gen_along h (regular site hp) (regular_zero site) Ψ (admissible_good ha) hd
  raised Ψ _ _ ha _ _ hd :=
    raised_along h (regular_one site) (regular_zero site) (regular site hp)
      (regular_zero site) Ψ (admissible_good ha) hd

/-- One periodic pulse for each prescribed derivative. The domain and unit
operator are independent of the derivative. -/
def marks : Marks U (frames b) (instrument b) h where
  P l := (Torus.pulse l).choose
  pulse l := (Torus.pulse l).choose_spec.1
  repeats l := (Torus.pulse l).choose_spec.2
  correction _ := 0
  domain _ := full b site
  unit _ := unitOp b h
  normal l := Direct.gen b h (regular site (Torus.pulse l).choose_spec.1.smooth)
    (regular_zero site)
  shift l := Direct.raised b h (regular_one site) (regular_zero site)
    (regular site (Torus.pulse l).choose_spec.1.smooth) (regular_zero site)
  acts l := pointwise b U h (Torus.pulse l).choose_spec.1.smooth

/-- The full generator identity holds before testing with centered marks. -/
theorem marks_bracket (l : Cov) :
    (marks b U h).unit l * (marks b U h).normal l -
      (marks b U h).normal l * (marks b U h).unit l = (marks b U h).shift l :=
  Direct.hypersurface b h (regular_one site) (regular_zero site)
    (regular site (Torus.pulse l).choose_spec.1.smooth) (regular_zero site)

theorem exact_marks : (marks b U h).Exact := by
  intro A _ l μ v
  unfold Acts.test
  rw [marks_bracket,sub_self ((marks b U h).shift l)]
  rfl

#print axioms pointwise
#print axioms marks
#print axioms marks_bracket
#print axioms exact_marks

end ADM.Slice.LocalAction.Realize
