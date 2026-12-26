import Formal.ClockFlagReader

/-!
Every local detector obeys one sharp bound. The same
rotated measurement works for every amount of dial bias.
It depends on visibility but not on the input label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (η : ℝ)
theorem exact_reading : chance (reader d η) η = ceiling d η := by
  refine le_antisymm (bound d η _) ?_
  have a := sum_le_sum (s:=univ) fun (i : ZMod d) _ => achieved_tag η i
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at a
  change _ ≤ Witness.score (reader d η) (tag η) at a
  rw [chance_eq,ceiling]
  have u : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add le_rfl a)
    (by positivity : (0:ℝ) ≤ 5*d))
  field_simp
  exact le_rfl

def optimum (d : ℕ) (η b : ℝ) := (1-b)/d + b*ceiling d η

variable (A B : Family (ZMod d) X) (y : ZMod d)
variable {b : ℝ} (h : 0 ≤ b) (s : b ≤ 1)
include h s

theorem attainable :
    guess (reader d η) η A B y b = optimum d η b := by
  rw [interpolates _ _ _ _ _ h s,exact_reading,optimum]

theorem optimal :
    IsGreatest {r : ℝ | ∃ Q, guess Q η A B y b = r} (optimum d η b) := by
  refine ⟨⟨_,attainable η A B y h s⟩,?_⟩
  rintro _ ⟨Q,rfl⟩
  rw [interpolates _ _ _ _ _ h s,optimum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound d η Q) h)

end ClockNetwork.Flag
