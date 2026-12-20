import Formal.ClockLampDirectionSector
import Formal.ClockLampDirectionIdentify

/-!
A sign test for three estimated Fourier coefficients.
The relative error allowances are 16, 55 and 70 percent.
The classifier uses the known sign of the calibration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
variable {f : Bool} {X : Edge → ℂ}

def classify (α β : ℂ) (w : ℂ) : Bool :=
  decide (0 < w.im * (triangle (line α β)).im)

theorem decoder (o : Setting α β) {u : ℂ} (g : 0 < u.re) :
    classify α β (triangle (data α β a t f)*u) = f := by
  obtain ⟨p,d⟩ := imaginary o
  unfold classify
  rw [oriented o]
  have r := mul_pos (sq_pos_of_ne_zero d) g
  cases f
  · simp only [Bool.false_eq_true,if_false,decide_eq_false_iff_not,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,p]
    linarith
  simp only [if_true,decide_eq_true_eq,Complex.mul_im,p]
  linarith

theorem relative {x y : ℂ} {r : ℝ} (m : x ≠ 0) (l : ‖y-x‖ ≤ r*‖x‖) :
    ‖y/x-1‖ ≤ r := by
  rw [← div_self m,← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr m)]
  exact l

theorem product_test {x y z : ℂ} (d : X (0,1) ≠ 0) (g : X (1,3) ≠ 0) (l : X (3,0) ≠ 0)
    (w : ‖x-X (0,1)‖ ≤ 16/100*‖X (0,1)‖)
    (v : ‖y-X (1,3)‖ ≤ 55/100*‖X (1,3)‖)
    (r : ‖z-X (3,0)‖ ≤ 70/100*‖X (3,0)‖) :
    ∃ u : ℂ, 0 < u.re ∧ x*y*z = triangle X * u := by
  refine ⟨(x/X (0,1))*(y/X (1,3))*(z/X (3,0)),three_parts ?_ ?_ ?_,?_⟩
  · apply sector (by norm_num)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (relative d w) 2]
  · apply sector (by norm_num)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (relative g v) 2]
  · apply sector (by norm_num)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (relative l r) 2]
  unfold triangle
  field_simp

theorem robust (o : Setting α β) {x y z : ℂ}
    (w : ‖x-data α β a t f (0,1)‖ ≤ 16/100*‖data α β a t f (0,1)‖)
    (v : ‖y-data α β a t f (1,3)‖ ≤ 55/100*‖data α β a t f (1,3)‖)
    (r : ‖z-data α β a t f (3,0)‖ ≤ 70/100*‖data α β a t f (3,0)‖) :
    classify α β (x*y*z) = f := by
  let c := data α β a t f
  have n : triangle c ≠ 0 := by
    unfold c
    rw [oriented o]
    split <;> simp [survives o]
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp n
  obtain ⟨k,l⟩ := mul_ne_zero_iff.mp i
  obtain ⟨u,g,b⟩ := product_test (X:=c) k l j w v r
  rw [b]
  exact decoder o g

end ClockNetwork.LampDirection
