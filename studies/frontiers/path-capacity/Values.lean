import Frontiers.path_capacity.extensions.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Numerical separation of the two candidate spectra, in nats.
The inequalities use opposite ends of each interval for the two factors. -/
namespace PathCode
open Real
noncomputable section

def oddVal := ends * (1-overlap)
def remTrace := 1-oddVal
def discr := remTrace^2 - 4*ends*middle*(overlap-far)
def gap := Real.sqrt discr
def low := (remTrace-gap)/2
def high := (remTrace+gap)/2
def small := (1-far)/2
def large := (1+far)/2

theorem discr_box :
    0.6611543320449567^2 ≤ discr ∧ discr ≤ 0.6611543320449568^2 := by
  obtain ⟨h,g⟩ := far_box
  unfold discr remTrace oddVal ends middle overlap
  constructor <;> linarith

theorem gap_eq : gap^2 = discr := Real.sq_sqrt (le_trans (sq_nonneg _) discr_box.1)

theorem gap_box : 0.6611543320449567 ≤ gap ∧ gap ≤ 0.6611543320449568 := by
  exact ⟨le_sqrt_of_sq_le discr_box.1,sqrt_le_iff.mpr ⟨by norm_num,discr_box.2⟩⟩

theorem odd_box : 0.313789130723957 ≤ oddVal ∧ oddVal ≤ 0.313789130723958 := by
  norm_num [oddVal,ends,middle,overlap]

theorem low_box : 0.012528268615543 ≤ low ∧ low ≤ 0.012528268615544 := by
  obtain ⟨h,g⟩ := gap_box
  unfold low remTrace oddVal ends middle overlap
  constructor <;> linarith

theorem high_box : 0.673682600660499 ≤ high ∧ high ≤ 0.673682600660500 := by
  obtain ⟨h,g⟩ := gap_box
  unfold high remTrace oddVal ends middle overlap
  constructor <;> linarith

theorem small_box : 0.434969603866768 ≤ small ∧ small ≤ 0.434969603866769 := by
  obtain ⟨h,g⟩ := far_box
  unfold small
  constructor <;> linarith

theorem large_box : 0.565030396133231 ≤ large ∧ large ≤ 0.565030396133232 := by
  obtain ⟨h,g⟩ := far_box
  unfold large
  constructor <;> linarith

theorem under {a x b c : ℝ} (bound : a ≤ x ∧ x ≤ b) (ha : 0 < a)
    (hc : 0 < c) (u : log b ≤ -c) : a*c ≤ negMulLog x := by
  have z := (Real.log_le_log (ha.trans_le bound.1) bound.2).trans u
  rw [Real.negMulLog,neg_mul,← mul_neg]
  exact mul_le_mul bound.1 (le_neg.mpr z) hc.le (ha.le.trans bound.1)

theorem over {a x b c : ℝ} (bound : a ≤ x ∧ x ≤ b) (ha : 0 < a)
    (hc : 0 < c) (u : -c ≤ log a) : negMulLog x ≤ b*c := by
  have z := u.trans (Real.log_le_log ha bound.1)
  rw [Real.negMulLog,neg_mul,← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le.mpr z) (ha.le.trans bound.1)).trans
    (mul_le_mul_of_nonneg_right bound.2 hc.le)

def three := negMulLog oddVal + negMulLog low + negMulLog high
def two := negMulLog small + negMulLog large

theorem advantage : two + 3/10^13 < three := by
  have a := under odd_box (by norm_num) (by norm_num) log_a
  have b := under low_box (by norm_num) (by norm_num) log_b
  have c := under high_box (by norm_num) (by norm_num) log_c
  have d := over small_box (by norm_num) (by norm_num) log_d
  have e := over large_box (by norm_num) (by norm_num) log_e
  unfold two three
  linarith

end
end PathCode
