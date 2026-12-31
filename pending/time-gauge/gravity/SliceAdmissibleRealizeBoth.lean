import SliceAdmissibleRealizeAlong

/-! # One-site and two-site actions with both orientations in the measured spectrum -/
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

namespace Both
open Shift (H)
open scoped InnerProductSpace


variable {b : Bundle} {x y : X} {A : Surface} {P Q : X → ℝ}

theorem point_down (ha : Admissible (geometry b) A) : Admissible (frames b) A :=
  ⟨ha.1,(patch_iff _).mp ha.2⟩

theorem pair_down (ha : Endpoint.TwoSite.Fits (geometry b) x y A) :
    Endpoint.TwoSite.Fits (frames b) x y A :=
  ⟨⟨ha.1.1,(patch_iff _).mp ha.1.2⟩,⟨ha.2.1,(patch_iff _).mp ha.2.2⟩⟩

variable (b : Bundle) (U : Set Surface) (h : ℝ)

theorem rule (x y : X) (hp : ContDiff ℝ ∞ P) :
    Rule U (geometry b) (device b) x y
      (generator b h (regular {x,y} hp))
      (-Complex.I * (h:ℂ)) (fun ξ => deform (geometry b ξ) P 0) := by
  refine ⟨0,?_⟩
  intro Ψ A _ ha p v hd
  rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
  exact normal_along h (regular {x,y} hp) Ψ (good_two (pair_down ha)) hd

/-- The bracket action is the actual raised generator on the same space. -/
theorem closure (x y : X) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) :
    Closure U (geometry b) (device b) h x y P Q (full b {x,y})
      (generator b h (regular {x,y} hp))
      (generator b h (regular {x,y} hq)) where
  products A _ _ := product_mem b x y A
  first := rule b U h x y hp
  second := rule b U h x y hq
  bracket := by
    rw [Both.bracket]
    refine ⟨0,?_⟩
    intro Ψ A _ ha p v hd
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact shift_along h (regular {x,y} hp) (regular {x,y} hq) Ψ (good_two (pair_down ha)) hd

theorem paired : Paired U (geometry b) (device b) h := by
  intro y hy
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := Endpoint.TwoSite.pulses_exist hy
  exact ⟨P,Q,_,_,_,hPQ,hP,hQ,closure b U h 0 y hPQ.smooth₁ hPQ.smooth₂⟩

/-- Every smooth lapse acts on the same one-site space, regardless of periodicity. -/
theorem pointwise {P : X → ℝ} (hp : ContDiff ℝ ∞ P) :
    Acts U (geometry b) (device b) P h 0 (full b site) (generator b h (regular_one site))
      (generator b h (regular site hp))
      (Direct.raised b h (regular_one site) (regular_zero site)
        (regular site hp) (regular_zero site)) where
  probe := mark_full b
  unit Ψ _ _ ha _ _ hd := by
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact normal_along h (regular_one site) Ψ (admissible_good (point_down ha)) hd
  pulse Ψ _ _ ha _ _ hd :=
    normal_along h (regular site hp) Ψ (admissible_good (point_down ha)) hd
  raised Ψ _ _ ha _ _ hd :=
    shift_along h (regular_one site) (regular site hp) Ψ (admissible_good (point_down ha)) hd

/-- One periodic pulse for each prescribed derivative. The domain and unit
operator are independent of the derivative. -/
def marks : Marks U (geometry b) (device b) h where
  P l := (Torus.pulse l).choose
  pulse l := (Torus.pulse l).choose_spec.1
  repeats l := (Torus.pulse l).choose_spec.2
  correction _ := 0
  domain _ := full b site
  unit _ := generator b h (regular_one site)
  normal l := generator b h (regular site (Torus.pulse l).choose_spec.1.smooth)
  shift l := Direct.raised b h (regular_one site) (regular_zero site)
    (regular site (Torus.pulse l).choose_spec.1.smooth) (regular_zero site)
  acts l := pointwise b U h (Torus.pulse l).choose_spec.1.smooth

/-- The full generator identity holds before testing with centered marks. -/
theorem marks_bracket (l : Cov) :
    (marks b U h).unit l * (marks b U h).normal l -
      (marks b U h).normal l * (marks b U h).unit l = (marks b U h).shift l :=
  Both.bracket b h (regular_one site) (regular site (Torus.pulse l).choose_spec.1.smooth)

theorem exact_marks : (marks b U h).Exact := by
  intro A _ l μ v
  unfold Acts.test
  rw [marks_bracket,sub_self ((marks b U h).shift l)]
  rfl

#print axioms closure
#print axioms paired
#print axioms pointwise
#print axioms marks_bracket
#print axioms exact_marks

end Both
end ADM.Slice.LocalAction.Realize
