import Formal.ClockLampFrameRoots

/-!
For two coordinates choose a single complex direction in
which both unit circle constraints reduce to the same real
quadratic. This also covers a fixed coordinate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem direction (x y : ℂ) :
    ∃ a : ℂ, Complex.normSq a = 1 ∧ (x*conj a).re = (y*conj a).re := by
  obtain ⟨c,h,e⟩ := align (x-y)
  refine ⟨c*Complex.I,by rw [Complex.normSq_mul,h,Complex.normSq_I,one_mul],?_⟩
  apply sub_eq_zero.mp
  rw [← Complex.sub_re,← sub_mul,map_mul,← mul_assoc,e,Complex.conj_I]
  simp

theorem rescale (x l a : ℂ) :
    (x * conj (a*l)).re = Complex.normSq l * (x/l * conj a).re := by
  by_cases h : l = 0
  · simp [h]
  have e : x * conj (a*l) = (Complex.normSq l:ℂ) * (x/l * conj a) := by
    rw [← Complex.mul_conj,map_mul]
    field_simp
  rw [e,Complex.re_ofReal_mul]

theorem on_circle {x l a : ℂ} (f : Complex.normSq x + Complex.normSq l = 1)
    (h : Complex.normSq a = 1) {s b : ℝ} (r : s^2 + 2*b*s = 1)
    (k : (x/l * conj a).re = b) :
    Complex.normSq (x + (s:ℂ) * (a*l)) = 1 := by
  have j : (x * conj ((s:ℂ) * (a*l))).re = s * (Complex.normSq l * b) := by
    rw [map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul,rescale,k]
  rw [Complex.normSq_add,j,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_mul,
    h,one_mul]
  linear_combination f + Complex.normSq l * r

end ClockNetwork.LampFrame
