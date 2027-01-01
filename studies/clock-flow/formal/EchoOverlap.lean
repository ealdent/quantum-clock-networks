import ClockFlow.EchoBound
import Mathlib.Analysis.Complex.Basic

/-! Exact Gaussian comparison and finite resource error.
The two complex coordinates of a Gaussian are numerator
and denominator of its inverse width. -/
noncomputable section
namespace ClockFlow.Return
open Real Complex

def width (x y : ℂ) := x-Complex.I*y

theorem gaussian (x y a b c : ℂ) :
    let z := width x y
    let t := x+Complex.I*y
    let i := Complex.I
    let u := t+i*a
    let v := 1+i*b*c*z
    let A := z-i*a*v
    let B := 1-i*b*c*u
    let h := a*b*c
    u*v+B*A = 2*x+h^2*x-i*(h^2*y+a*h+b*c*h*(x^2+y^2)+2*h*y) := by
  dsimp [width]
  ring_nf
  simp only [show Complex.I^5 = Complex.I by
    rw [pow_succ,show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num,
    show Complex.I^3 = -Complex.I by
    rw [pow_succ,Complex.I_sq,neg_one_mul],show Complex.I^4 = 1 by
    rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num]
  ring

theorem probe_energy (x y c n : ℝ) (h : 0 < x) :
    2*n*c*x - c*(x^2-y^2)*(n/x) = c*(x^2+y^2)*(n/x) := by
  field_simp
  ring

theorem energy_squeeze (p n x c : ℝ) (hp : 0 < p) (hn : 1 < n) (hc : 0 < c) :
    let d := c*n*(n-1)
    p + (c*n^2+x^2)/p = p+(d+x^2)/p + c*n/p ∧ 0 < c*n/p := by
  intro d
  constructor
  · unfold d; ring
  · have : 0 < n := by linarith
    positivity

theorem finite {m : ℂ} {e r b : ℝ} (j : 1-m.re ≤ e*r+b) :
    max 0 (1-e*r-b) ≤ ‖m‖ :=
  max_le (norm_nonneg _) (le_trans (by linarith : 1-e*r-b ≤ m.re) (re_le_norm m))

end ClockFlow.Return
