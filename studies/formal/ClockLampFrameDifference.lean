import Formal.ClockLampFrameGain

/-!
The squared length of the difference of the two rank-one
matrices equals twice the Gram determinant for inputs of equal
weight. A common intensity profile kills its diagonal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable (u v : I → ℂ)

def area := weight u ^ 2 - Complex.normSq (overlapSum u v)

def Balanced := ∀ i, Complex.normSq (v i) = Complex.normSq (u i)

theorem same (h : Balanced u v) : weight v = weight u :=
  sum_congr rfl fun i _ => h i

omit [Fintype I] in
theorem diagonal (h : Balanced u v) (i : I) : delta u v i i = 0 := by
  simp [delta,Complex.mul_conj,h i]

omit [Fintype I] in
theorem transpose (i j : I) : delta u v j i = conj (delta u v i j) := by
  simp [delta,mul_comm]

omit [Fintype I] in
theorem reverse (i j : I) :
    Complex.normSq (delta u v j i) = Complex.normSq (delta u v i j) := by
  rw [transpose,Complex.normSq_conj]

theorem dot_square : (Complex.normSq (overlapSum u v):ℂ) =
    ∑ i, ∑ j, (u i * conj (u j)) * conj (v i * conj (v j)) := by
  rw [← Complex.mul_conj]
  simp only [overlapSum,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem trace (h : Balanced u v) :
    ∑ i, ∑ j, Complex.normSq (delta u v i j) = 2 * area u v := by
  have m := congrArg Complex.re (dot_square u v)
  simp only [Complex.ofReal_re,Complex.re_sum] at m
  have s : ∑ i, ∑ j, Complex.normSq (u i) * Complex.normSq (u j) = weight u ^ 2 := by
    simp only [weight,pow_two,← mul_sum,← sum_mul]
  simp only [delta,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_conj,h _,
    sum_add_distrib,sum_sub_distrib,← mul_sum,area]
  simp only [← mul_sum] at s
  rw [s,← m]
  ring

end ClockNetwork.LampFrame
