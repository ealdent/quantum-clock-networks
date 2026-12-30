import ModularTime.BackPaired

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

def dot (x y : ℂ) := x.re*y.re + x.im*y.im
def area (x y : ℂ) := x.re*y.im - x.im*y.re

theorem dot_fix {x y u : ℂ} (a : ‖x‖^2=‖y‖^2) (b : ‖x-u‖^2=‖y-u‖^2) :
    dot u x = dot u y := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im] at a b
  unfold dot
  linarith

theorem real_fix {x y u : ℂ} (e : dot u x = dot u y) (h : u.im=0) (nz : u ≠ 0) :
    x.re = y.re := by
  have hu : u.re ≠ 0 := fun z => nz (Complex.ext z h)
  exact mul_left_cancel₀ hu (by simpa [dot,h] using e)

theorem cross_fix {x y u v : ℂ} (e : dot u x = dot u y) (d : dot v x = dot v y)
    (nz : area u v ≠ 0) : x = y := by
  unfold dot at e d
  apply Complex.ext
  · apply mul_left_cancel₀ nz
    unfold area
    linear_combination v.im * e - u.im * d
  · apply mul_left_cancel₀ nz
    unfold area
    linear_combination u.re * d - v.re * e

theorem im_sq {x y : ℂ} (a : ‖x‖^2=‖y‖^2) (b : x.re=y.re) :
    x.im^2=y.im^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,b] at a
  linarith

theorem area_line {x y : ℝ → ℂ} (a : AnalyticLine x) (b : AnalyticLine y) :
    AnalyticLine (fun t => area (x t) (y t)) :=
  ((re_line a).mul (im_line b)).sub ((im_line a).mul (re_line b))


variable {f g : Table} {m n : ℕ}

theorem Readings.forward (e : Readings f g m) (prev : Agree f g n)
    {w : Word} (len : w.length=n+1) (le : n+1 ≤ m) :
    dot (f w.tail) (f w) = dot (f w.tail) (g w) := by
  have h := e.no w (len.le.trans le)
  rw [← prev w.tail (by simp [len])] at h
  exact dot_fix (e.yes w (len.le.trans le)) h

theorem Readings.backward (e : Readings f g m) (af : Flip f) (ag : Flip g)
    (prev : Agree f g n) {w : Word} (len : w.length=n+1) (le : n+1 ≤ m) :
    dot (f w.dropLast) (f w) = dot (f w.dropLast) (g w) := by
  have d := e.forward prev (w:=w.reverse) (by simp [len]) le
  simpa [List.tail_reverse,af _,ag _,dot] using d

end ModularTime.ReturnTest

