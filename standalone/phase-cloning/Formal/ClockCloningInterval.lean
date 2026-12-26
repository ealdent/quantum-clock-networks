import Formal.ClockCloningDeterminism

/-!
Enclose the heralding probability on a parameter interval. Each
positive sum in the ratio is decreasing. Monotonicity of their ratio
is neither needed nor assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

variable {b : ℝ}

theorem shrinking (h : 0 ≤ a) (l : a ≤ b) (q : ZMod d) :
    perEntry b q ^ 2 ≤ perEntry a q ^ 2 := by
  have p : Witness.price a q ≤ Witness.price b q :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right l (excess_nn q))
  have v := one_div_le_one_div_of_le (price_pos h q) p
  simp only [one_div] at v
  exact pow_le_pow_left₀ (entry_pos (h.trans l) q).le
    (div_le_div_of_nonneg_right v (Nat.cast_nonneg _)) _

theorem volume_le (h : 0 ≤ a) (l : a ≤ b) : volume d b ≤ volume d a :=
  sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (shrinking h l q) (Nat.cast_nonneg _)

theorem peak_le (h : 0 ≤ a) (l : a ≤ b) : peak d b ≤ peak d a :=
  sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (shrinking h l q)
    (by unfold copies; split <;> norm_num)

theorem interval {t : ℝ} (h : 0 ≤ a) (p : a ≤ t) (q : t ≤ b) :
    2 * volume d b / peak d a / d ≤ success d t ∧
      success d t ≤ 2 * volume d a / peak d b / d := by
  have w := h.trans p
  have z := w.trans q
  exact ⟨div_le_div_of_nonneg_right
    (div_le_div₀ (mul_nonneg (by norm_num) (volume_pos w).le)
      (mul_le_mul_of_nonneg_left (volume_le w q) (by norm_num)) (peak_pos w) (peak_le h p))
    (Ensemble.dp d).le,div_le_div_of_nonneg_right
    (div_le_div₀ (mul_nonneg (by norm_num) (volume_pos h).le)
      (mul_le_mul_of_nonneg_left (volume_le h p) (by norm_num)) (peak_pos z) (peak_le w q))
    (Ensemble.dp d).le⟩

end ClockNetwork.Cloning
