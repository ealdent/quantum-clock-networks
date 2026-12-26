import Mathlib.Analysis.Complex.CauchyIntegral

/-! A primitive through a vanishing boundary arc. Work with the continuous
extension clamped at the two boundaries of the horizontal strip. -/
noncomputable section
namespace ClockFlow.Edge
open Complex Filter Topology Set MeasureTheory
variable {f : ℂ → ℂ} {c h : ℝ} {z w : ℂ}

def band (h : ℝ) := {z : ℂ | 0 < z.im ∧ z.im < h}
def side (c h : ℝ) := {z : ℂ | c < z.re ∧ z.im < h}

structure Boundary (c h : ℝ) (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  diff : DifferentiableOn ℂ f (band h)
  silent : ∀ x : ℂ, c < x.re → x.im ≤ 0 → f x = 0

def prim (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  I * ∫ y in (0:ℝ)..z.im, f (z.re + y*I)

theorem Boundary.below (a : Boundary c h f) (l : c < z.re) (b : z.im ≤ 0) : prim f z = 0 := by
  unfold prim
  have e : EqOn (fun y : ℝ => f (z.re+y*I)) (fun _ => (0:ℂ)) (uIcc 0 z.im) := by
    intro y hy
    rw [uIcc_of_ge b] at hy
    exact a.silent _ (by simpa using l) (by simpa using hy.2)
  rw [intervalIntegral.integral_congr e]
  simp

theorem Boundary.horizontal (a : Boundary c h f)
    (p : z ∈ side c h) (l : c < w.re) :
    prim f (w.re+z.im*I) - prim f z = ∫ x in z.re..w.re, f (x+z.im*I) := by
  have left : ∀ x ∈ uIcc z.re w.re, c < x :=
    fun x hx => (lt_min p.1 l).trans_le hx.1
  by_cases b : z.im ≤ 0
  · rw [a.below (by simpa using l) (by simpa using b),a.below p.1 b,sub_zero]
    have e : EqOn (fun x : ℝ => f (x+z.im*I)) (fun _ => (0:ℂ)) (uIcc z.re w.re) := by
      intro x hx
      exact a.silent _ (by simpa using left x hx) (by simpa using b)
    rw [intervalIntegral.integral_congr e]
    simp
  have d : DifferentiableOn ℂ f
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min 0 z.im) (max 0 z.im)) := by
    rw [min_eq_left (le_of_not_ge b),max_eq_right (le_of_not_ge b)]
    exact a.diff.mono fun x hx => ⟨hx.2.1,hx.2.2.trans p.2⟩
  have g := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (z.re:ℂ) (w.re+z.im*I) a.cont.continuousOn (by simpa using d)
  have e : EqOn (fun x : ℝ => f x) (fun _ => (0:ℂ)) (uIcc z.re w.re) := by
    intro x hx
    exact a.silent _ (left x hx) le_rfl
  simp only [prim, ofReal_re,ofReal_im,add_re,add_im,mul_re,mul_im,I_re,I_im,
    ofReal_zero,zero_mul,zero_add,sub_zero,add_zero,mul_zero,mul_one,
    smul_eq_mul] at g ⊢
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero] at g
  linear_combination g

theorem Boundary.bend (a : Boundary c h f)
    (p : z ∈ side c h) (l : c < w.re) :
    prim f w - prim f z =
      (∫ x in z.re..w.re, f (x+z.im*I)) + I * ∫ y in z.im..w.im, f (w.re+y*I) := by
  rw [← a.horizontal p l]
  have k : Continuous (fun y : ℝ => f (w.re+y*I)) := by have := a.cont; fun_prop
  unfold prim
  simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,
    sub_zero,add_zero,zero_add,mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 z.im)
    (k.intervalIntegrable z.im w.im)]
  ring

end ClockFlow.Edge
