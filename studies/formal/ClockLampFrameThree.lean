import Formal.ClockLampFrameDifference

/-!
On three coordinates each pair contributes once to the
discriminant. The cyclic product is purely imaginary because
the matrix difference has rank at most two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable (u v : Fin 3 → ℂ) (h : Balanced u v)
include h

theorem length :
    Complex.normSq (delta u v 1 2) + Complex.normSq (delta u v 2 0) +
      Complex.normSq (delta u v 0 1) = area u v := by
  have g := trace u v h
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at g
  change Complex.normSq (delta u v 0 0) + (Complex.normSq (delta u v 0 1) +
    Complex.normSq (delta u v 0 2)) + (Complex.normSq (delta u v 1 0) +
    (Complex.normSq (delta u v 1 1) + Complex.normSq (delta u v 1 2)) +
    (Complex.normSq (delta u v 2 0) + (Complex.normSq (delta u v 2 1) +
    Complex.normSq (delta u v 2 2)))) = _ at g
  rw [diagonal _ _ h,diagonal _ _ h,diagonal _ _ h,map_zero,
    reverse u v 2 0,reverse u v 0 1,reverse u v 1 2] at g
  linarith

theorem cyclic :
    (delta u v 1 2 * delta u v 2 0 * delta u v 0 1).re = 0 := by
  have d :
      delta u v 0 0 * (delta u v 1 1 * delta u v 2 2 - delta u v 1 2 * delta u v 2 1)
      - delta u v 0 1 * (delta u v 1 0 * delta u v 2 2 - delta u v 1 2 * delta u v 2 0)
      + delta u v 0 2 * (delta u v 1 0 * delta u v 2 1 - delta u v 1 1 * delta u v 2 0) = 0 := by
    unfold delta
    ring
  let t := delta u v 1 2 * delta u v 2 0 * delta u v 0 1
  have e : t + conj t = 0 := by
    simp only [diagonal _ _ h] at d
    simp only [t,map_mul,← transpose]
    linear_combination d
  have j := congrArg Complex.re e
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at j
  change t.re = 0
  linarith

end ClockNetwork.LampFrame
