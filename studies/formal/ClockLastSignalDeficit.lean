import Formal.ClockLastSignalPlacement

/-!
Keep the nonnegative remainder in the scalar optimization. It quantifies the loss for every positive first return away from its unique optimal magnitude.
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

def penalty (d : ℕ) (a : ℝ) := (a-stay d)^2 * (a+2*stay d) * a^(d-1)

theorem remainder (p : 0 < d) (x : ℝ) (w : 0 < x) :
    (1-x^2) * x^d + penalty d x ≤ peak d := by
  obtain ⟨u,_,h,k⟩ := LateSign.tuning p
  have j : (1-x^2)*x + (x-stay d)^2 * (x+2*stay d) =
      leak d ^ 2 * (1 + d * (stay d / x - 1))*x := by
    rw [mul_assoc,add_mul,one_mul,mul_assoc,sub_mul (stay d / x),div_mul_cancel₀ _ w.ne',one_mul]
    linear_combination -x * h + (x-stay d) * k
  have b := one_add_mul_le_pow (show -2 ≤ stay d / x - 1 by
    linarith [show 0 < stay d / x by positivity]) d
  have t : x*x^(d-1) = x^d := by rw [← pow_succ',Nat.sub_add_cancel p]
  calc
    _ = leak d ^ 2 * (1 + d * (stay d / x - 1)) * x^d := by
      have e := congrArg (· * x^(d-1)) j
      dsimp only at e
      rwa [add_mul,mul_assoc (1-x^2),mul_assoc (leak d ^ 2 * _),t] at e
    _ ≤ leak d ^ 2 * (1 + (stay d / x - 1))^d * x^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [add_sub_cancel,mul_assoc,← mul_pow,div_mul_cancel₀ _ w.ne']
      rfl

theorem positive (p : 0 < d) : 0 < peak d := by
  obtain ⟨a,b,_⟩ := LateSign.tuning p
  unfold LateSign.peak
  positivity

theorem strict (p : 0 < d) (x : ℝ) (w : 0 ≤ x) (e : x ≠ stay d) :
    (1-x^2) * x^d < peak d := by
  rcases w.eq_or_lt with rfl|q
  · rw [zero_pow p.ne',mul_zero]
    exact positive p
  have g := (LateSign.tuning p).1
  have j : 0 < (x-stay d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr e)
  have h : 0 < penalty d x := by unfold penalty; positivity
  exact (lt_add_of_pos_right _ h).trans_le (remainder p x q)

end ClockNetwork.LastSignal
