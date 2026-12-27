import Formal.ClockLampDirectionLoop

/-!
Relative error disks imply phase bounds. Three such sectors
keep the product in the open right half-plane. These real
inequalities avoid any choice of argument branch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def Sector (k : ℝ) (z : ℂ) := 0 < z.re ∧ |z.im| ≤ k*z.re

theorem sector {k : ℝ} {z : ℂ} (b : 0 ≤ k)
    (d : (1+k^2)*‖z-1‖^2 ≤ k^2) : Sector k z := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero] at d
  have g : 0 < z.re := by
    by_contra! l
    have w : 1 ≤ (z.re-1)*(z.re-1)+z.im*z.im := by nlinarith [sq_nonneg z.im]
    nlinarith [mul_le_mul_of_nonneg_left w (show 0 ≤ 1+k^2 by positivity)]
  refine ⟨g,le_of_sq_le_sq ?_ (mul_nonneg b g.le)⟩
  rw [sq_abs]
  nlinarith only [d,sq_nonneg (1-(1+k^2)*z.re),sq_nonneg (k*z.im),
    mul_le_mul_of_nonneg_left d (sq_nonneg k)]

theorem two_parts {k l : ℝ} {x y : ℂ} (f : Sector k x) (g : Sector l y) :
    x.im*y.im ≤ k*l*(x.re*y.re) := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul f.2 g.2 (abs_nonneg _) ((abs_nonneg _).trans f.2)).trans_eq (by ring)

theorem three_parts {x y z : ℂ} (f : Sector (1/6) x) (g : Sector (2/3) y) (w : Sector 1 z) :
    0 < (x*y*z).re := by
  rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
  linarith only [mul_le_mul_of_nonneg_right (two_parts f g) w.1.le,
    mul_le_mul_of_nonneg_right (two_parts f w) g.1.le,
    mul_le_mul_of_nonneg_right (two_parts g w) f.1.le,
    mul_pos (mul_pos f.1 g.1) w.1]

end ClockNetwork.LampDirection
