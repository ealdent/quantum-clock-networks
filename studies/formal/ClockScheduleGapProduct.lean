import Formal.ClockScheduleGapBound

/-!
Unit complex phases accumulate at most linearly under multiplication and taking natural powers. The squared bound is convenient for comparison to state overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}


theorem product (h : ‖a‖ = 1) (u : ‖f‖ = 1) :
    ‖a*c - b*f‖ ≤ ‖a-b‖ + ‖c-f‖ := by
  rw [show a*c-b*f = (a-b)*f + a*(c-f) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,u,h,mul_one,one_mul])

theorem quotient (h : ‖a‖ = 1) (u : ‖f‖ = 1)
    (p : ‖a-b‖^2 ≤ 2*B) (q : ‖c-f‖^2 ≤ 2*B) :
    ‖a*conj c - b*conj f‖^2 ≤ 8*B := by
  have z := product (b:=b) (c:=conj c) h ((Complex.norm_conj f).trans u)
  rw [← map_sub,Complex.norm_conj] at z
  refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
  linarith only [p,q,sq_nonneg (‖a-b‖ - ‖c-f‖)]

theorem power (h : ‖a‖ = 1) (u : ‖b‖ = 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (product (by rw [norm_pow,h,one_pow]) u).trans (add_le_add_right ih _)

theorem squared (h : ‖a‖ = 1) (u : ‖b‖ = 1) (n : ℕ) :
    ‖a^n-b^n‖^2 ≤ (n:ℝ)^2*‖a-b‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (power h u n) _

end ClockNetwork.ScheduleGap
