import Formal.ClockLastSignalPhase

/-!
The complex endpoint triangle itself lies on a circle fixed by the dimension and the first-return modulus. This gives a phase-independent equality condition using only measured overlaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def radius (d : ℕ) (a : ℝ) := (1-a^2) * a^d

def axis (a : ℝ) : ℂ := (a:ℂ)^4

theorem splitter (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    triangle (LateSign.orbit n a b z) (n+1) (n+1) =
      axis a + (radius (n+2) a : ℂ) * ((-1:ℂ)^n * conj (z^(n+1))) := by
  change echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z _) = _
  rw [← two_mul,LateSign.final_echo n h,LateSign.return_value,axis,radius,
    show 1-a^2=b^2 by linarith,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,map_neg,
    Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  rw [neg_eq_neg_one_mul (a:ℂ),mul_pow,pow_add]
  ring

theorem circle (c : Coordinates f n w a b z) :
    ‖triangle f (n+1) (n+1) - axis a‖ = radius (n+2) a := by
  have p : ‖z‖ = 1 := by
    have e := c.law.unit
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have j : 0 ≤ radius (n+2) a := by
    have l := c.nonneg
    rw [radius,show 1-a^2=b^2 by linarith [c.law.norm]]
    positivity
  rw [c.triangles,splitter n c.law.norm,add_sub_cancel_left,norm_mul,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,Complex.norm_conj,norm_pow,p,one_pow,
    Complex.norm_real,Real.norm_of_nonneg j,one_mul,mul_one]

theorem center_re (a : ℝ) : (axis a).re = a^4 := by
  rw [axis,← Complex.ofReal_pow,Complex.ofReal_re]

theorem center_im (a : ℝ) : (axis a).im = 0 := by
  rw [axis,← Complex.ofReal_pow,Complex.ofReal_im]

theorem vertical_iff (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = radius (n+2) a ↔
      (triangle f (n+1) (n+1)).re = a^4 := by
  rw [← circle c]
  let y := triangle f (n+1) (n+1) - axis a
  have e : ‖y‖^2 = y.re * y.re + y.im * y.im := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have l : y.re = (triangle f (n+1) (n+1)).re - a^4 := by
    simp [y,center_re]
  have p : y.im = (triangle f (n+1) (n+1)).im := by
    simp [y,center_im]
  rw [← p,← sub_eq_zero (a:=(triangle f (n+1) (n+1)).re),← l]
  change |y.im| = ‖y‖ ↔ y.re = 0
  constructor
  · intro h
    rw [← h,sq_abs] at e
    exact sq_eq_zero_iff.mp (by nlinarith)
  intro h
  nlinarith [sq_abs y.im,norm_nonneg y,abs_nonneg y.im]

end ClockNetwork.LastSignal
