import Formal.ClockLateSignOdds

/-!
Evaluate the first useful phase around the three dates 0, n+1, 2(n+1). A fixed root of i puts it in quadrature.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def turn (n : ℕ) := ToneRead.spin (Real.pi/2 / (n+1:ℕ))

theorem turn_unit (n : ℕ) : Complex.normSq (turn n) = 1 := by
  rw [turn,Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]

theorem quadrature (n : ℕ) : turn n ^ (n+1) = Complex.I := by
  have q : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [turn,ToneRead.power,mul_div_cancel₀ _ q]
  apply Complex.ext
  · rw [(ToneRead.components _).1,Real.cos_pi_div_two,Complex.I_re]
  · rw [(ToneRead.components _).2,Real.sin_pi_div_two,Complex.I_im]

theorem signal (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    |(triangle (orbit n a b z) (n+1) (n+1)).im| =
      b^2 * |a|^(n+2) * |(z^(n+1)).im| := by
  change |(echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z _)).im| = _
  rw [← two_mul,final_echo n h,return_value,← pow_two,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,
    Complex.ofReal_re,Complex.conj_im,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re]
  simp only [abs_mul,abs_neg,abs_pow,pow_add,sq_abs]
  ring

theorem strength (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) :
    |(triangle (orbit n a b (turn n)) (n+1) (n+1)).im| = b^2 * a^(n+2) := by
  rw [signal n h,quadrature,Complex.I_im,abs_one,mul_one,abs_of_pos p]

end ClockNetwork.LateSign
