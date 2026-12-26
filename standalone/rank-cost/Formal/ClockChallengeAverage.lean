import Formal.ClockChallengeShift

/-!
Sampling in proportion to the link factors makes the variation
sum depend only on one observed mean loss.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

theorem average (p f : Z → ℝ) (h : ∀ j, 0 ≤ p j) (t : ∑ j, p j = 1)
    (r : ∀ j, 0 ≤ f j) :
    ∑ j, p j * Real.sqrt (f j) ≤ Real.sqrt (∑ j, p j * f j) := by
  let m := ∑ j, p j * Real.sqrt (f j)
  have w : 0 ≤ ∑ j, p j * f j :=
    sum_nonneg fun j _ => mul_nonneg (h j) (r j)
  have e (j : Z) : 0 ≤ p j * f j - (p j * Real.sqrt (f j)) * (2*m) + p j * m^2 := by
    have a := mul_nonneg (h j) (sq_nonneg (Real.sqrt (f j)-m))
    rw [sub_sq,Real.sq_sqrt (r j)] at a
    exact a.trans_eq (by ring)
  have z := sum_nonneg (s:=univ) (fun j _ => e j)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,t,one_mul] at z
  change 0 ≤ (∑ j, p j * f j) - m * (2*m) + m^2 at z
  change m ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt w]
  linarith only [z]

namespace Reader
variable [Nonempty Z] (D : Reader H Y) (L : Z → Link H P)
theorem weighted (b : Sharp P) :
    ∑ j, (L j).factor * Real.sqrt (D.pair (L j)) ≤
    Storage.bill L * Real.sqrt (D.score L) := by
  have a := average (prior L) (fun j => D.pair (L j)) (fun i => (positive L i).le)
    (normalized L) (fun j => (D.pair_iv (L j) b).1)
  have g := mul_le_mul_of_nonneg_left a (total_pos L).le
  rw [mul_sum] at g
  refine le_trans (le_of_eq ?_) g
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,prior,mul_div_cancel₀ _ (total_pos L).ne']
end Reader

end ClockNetwork.Challenge
