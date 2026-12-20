import Formal.ClockLampLimitSignal

/-!
Remove the two phase angles from the overlap. Closing the lamp
triangle determines all three real cross terms by squared lengths.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
variable {x y z T : ℝ} {u v : ℂ}

theorem sides (f : Complex.normSq u = x^2) (g : Complex.normSq v = y^2)
    (e : u + v + (z:ℂ) = 0) :
    2*(u*conj v).re = z^2-x^2-y^2 ∧
      2*z*u.re = y^2-x^2-z^2 ∧ 2*z*v.re = x^2-y^2-z^2 := by
  have h : u+v = -(z:ℂ) := eq_neg_of_add_eq_zero_left e
  have l : u+(z:ℂ) = -v := by linear_combination e
  have m : v+(z:ℂ) = -u := by linear_combination e
  have a := congrArg Complex.normSq h
  have b := congrArg Complex.normSq l
  have c := congrArg Complex.normSq m
  simp only [Complex.normSq_add,f,g,Complex.normSq_neg,Complex.normSq_ofReal,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at a b c
  exact ⟨by rw [Complex.mul_re]; linarith,by linarith,by linarith⟩

def square (x y z T : ℝ) := x*y*(1-2*z) + T*(x+y-4*x*y)/z

theorem closed (f : Complex.normSq u = x^2) (g : Complex.normSq v = y^2)
    (e : u + v + (z:ℂ) = 0) (b : z ≠ 0) (l : x+y+z = 1) (T : ℝ) :
    (x^2+y^2+T)^2 - Complex.normSq ((x:ℂ)*u + (y:ℂ)*v + T) = square x y z T := by
  obtain ⟨i,j,k⟩ := sides f g e
  have c : ((x:ℂ)*u * conj ((y:ℂ)*v)).re = x*y*(u*conj v).re := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [Complex.normSq_add,Complex.normSq_mul,f,g,Complex.normSq_ofReal,c,
    Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,mul_zero,
    sub_zero,zero_mul] at i ⊢
  unfold square
  field_simp
  linear_combination -x*y*z*i - T*x*j - T*y*k +
    (x*y*z*(x+y-z+1)+T*(x*(x+z-y+1)+y*(y+z-x+1)))*l

end ClockNetwork.LampLimit
