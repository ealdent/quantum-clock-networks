import Formal.ClockCloningOneFidelity

/-!
Sharp acceptance with one successful Kraus operator, including noncovariant operations that could have coherently combined the two middle shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

open MeasureTheory
open scoped RingHaar

namespace Single
open Unique Operational

variable {F : Unit → Matrix3 d}

theorem bound (h : 0 ≤ a) (g : Contractive F) (p : 0 < acceptance F)
    (s : a * accuracy d a ≤ a * localFidelity F) (j : optimum d a ≤ jointFidelity F) :
    acceptance F ≤ rate d a ∧
    (rate d a ≤ acceptance F → center d ≠ upper d → c F a false = 0 ∨ c F a true = 0) := by
  have e := from_scores h p s j
  have w := volume_pos (d:=d) h
  rw [acceptance_eq,Ensemble.probability,Unique.amount h e,rate]
  change total F a * volume d a / d ≤ _ ∧ (_ ≤ total F a * volume d a / d → _)
  rw [div_le_div_iff_of_pos_right (Ensemble.dp d),div_le_div_iff_of_pos_right (Ensemble.dp d),
    le_div_iff₀ (width_pos h),div_le_iff₀ (width_pos h),mul_right_comm]
  constructor
  · exact mul_le_of_le_one_left w.le (upper_bound h e g)
  intro t v
  apply pure h e g v
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact t) w

theorem best (d : ℕ) [NeZero d] (h : 0 ≤ a) :
    (∃ F : Unit → Matrix3 d, Contractive F ∧ 0 < acceptance F ∧
      localFidelity F = accuracy d a ∧ jointFidelity F = optimum d a ∧
      acceptance F = rate d a ∧ ∀ z, normOut (F ()) (input d z) = rate d a) ∧
    ∀ F : Unit → Matrix3 d, Contractive F → 0 < acceptance F →
      a * accuracy d a ≤ a * localFidelity F → optimum d a ≤ jointFidelity F →
      acceptance F ≤ rate d a := by
  refine ⟨⟨operator d a false,contract _ h,?_,first _ h,joint _ h,probability _ h,flat _ h⟩,
    fun _ g p s j => (bound h g p s j).1⟩
  rw [probability _ h,rate]
  exact div_pos (div_pos (volume_pos h) (width_pos h)) (Ensemble.dp d)

theorem strictly_less (h : 0 ≤ a) (v : center d ≠ upper d) :
    rate d a < Cloning.success d a := by
  rw [compare h]
  apply mul_lt_of_lt_one_right (success_pos h)
  rw [div_lt_iff₀ (mul_pos (by norm_num) (width_pos h)),one_mul,← even_width v]
  exact lt_add_of_pos_right _ (tie_pos h)

theorem same (h : 0 ≤ a) (v : Odd d) : rate d a = Cloning.success d a := by
  have w := mul_pos (by norm_num : (0:ℝ) < 2) (width_pos (d:=d) h)
  rw [compare h,odd_width (odd_iff.mp v),div_self w.ne',mul_one]

end Single

end ClockNetwork.Cloning
