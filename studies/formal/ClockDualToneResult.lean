import Formal.ClockDualToneLaw

/-!
Quarter-cycle calibration at a reduced positive fraction.
Only odd denominators permit an advantage on every input.
In that case the number of binary calls grows quadratically
with p+q for a fixed high confidence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}

variable (b : 0 < p) (d : 0 < q) (h : p.Coprime q)
include b d h

theorem fraction (β : ℝ) :
    (Better (oriented (pair ((p:ℝ)/q) β)) Prod.snd ↔ 0 < radius p q β) ∧
    (Reliable (oriented (pair ((p:ℝ)/q) β)) Prod.snd (ask ((p:ℝ)/q)) ↔
      0 < radius p q β) :=
  decision (rational h d β) (by positivity)

theorem parity :
    Better (oriented (pair ((p:ℝ)/q) (π/2))) Prod.snd ↔ Odd q := by
  rw [(fraction b d h _).1]
  rcases Nat.even_or_odd q with g|g
  · rw [even g,← Nat.not_even_iff_odd]
    simp [g]
  rw [odd g]
  exact iff_of_true (by positivity) g

theorem cost (a : Odd q) (g : 0 < ε) (w : ε ≤ 1/8) :
    ∃ n, Least ((p:ℝ)/q) (π/2) ε n ∧
      ((p:ℝ)+q)^2 * log (1/ε) / 24 ≤ n ∧
      (n:ℝ) ≤ 150 * ((p:ℝ)+q)^2 * log (1/ε) := by
  have s : 0 < radius p q (π/2) := by rw [odd a]; positivity
  obtain ⟨n,e,l,u⟩ := law (rational h d _) (by positivity) s (radius_small b d _) g w
  rw [odd a,div_pow] at l u
  have f : 0 < ((p:ℝ)+q)^2 := by positivity
  have t : 0 < (2*((p:ℝ)+q))^2 := by positivity
  rw [← mul_div_assoc,le_div_iff₀ t] at l
  rw [← mul_div_assoc,div_le_iff₀ t] at u
  refine ⟨n,e,?_,?_⟩
  · have y : π^2 ≤ 16 := by nlinarith [pi_pos,pi_lt_four]
    linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have y : 4 ≤ π^2 := by nlinarith [pi_gt_three]
  linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end ClockNetwork.DualTone
