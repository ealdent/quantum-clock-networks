import Frontiers.path_capacity.extensions.Cosine

/-! A three-level energy clock whose three sampled dates beat one bit.
Isolate the spectral intervals with rational arithmetic. -/
namespace PathClock.Dial
open Real
noncomputable section

def near := (7 + 9 * cos 1) / 16
def far := (9 * (cos 1)^2 - 1) / 8
def odd := 63/128 * (1 - (cos 1)^2)
def product := 441/16384 * (1 - cos 1)^2
def delta := (1 - odd)^2 - 4*product
def small := (1 - odd - Real.sqrt delta)/2
def large := (1 - odd + Real.sqrt delta)/2

set_option maxHeartbeats 900000 in
theorem cos_box : 0.5403023058 ≤ cos 1 ∧ cos 1 ≤ 0.5403023059 := by
  obtain ⟨a,b⟩ := PathCode.cosine (show (0:ℝ) ≤ 1 by norm_num) le_rfl 4
  refine ⟨le_trans ?_ a,b.trans ?_⟩ <;>
    norm_num [PathCode.series,Finset.sum_range_succ,Nat.factorial]

theorem odd_box : 0.3485048855 ≤ odd ∧ odd ≤ 0.3485048856 := by
  obtain ⟨a,b⟩ := cos_box
  unfold odd
  constructor <;> nlinarith

theorem product_box : 0.00568804862 ≤ product ∧ product ≤ 0.00568804864 := by
  obtain ⟨a,b⟩ := cos_box
  unfold product
  constructor <;> nlinarith

theorem delta_box : 0.6337930966 ^ 2 ≤ delta ∧ delta ≤ 0.6337930971 ^ 2 := by
  obtain ⟨a,b⟩ := odd_box
  obtain ⟨c,d⟩ := product_box
  unfold delta
  constructor <;> nlinarith

theorem gap_box : 0.6337930966 ≤ Real.sqrt delta ∧ Real.sqrt delta ≤ 0.6337930971 :=
  ⟨le_sqrt_of_sq_le delta_box.1,sqrt_le_iff.mpr ⟨by norm_num,delta_box.2⟩⟩

theorem small_box : 0.008851008 ≤ small ∧ small ≤ 0.008851010 := by
  unfold small
  constructor <;> linarith [odd_box.1,odd_box.2,gap_box.1,gap_box.2]

theorem large_box : 0.642644105 ≤ large ∧ large ≤ 0.642644106 := by
  unfold large
  constructor <;> linarith [odd_box.1,odd_box.2,gap_box.1,gap_box.2]

theorem even_product : small * large = product := by
  have r := Real.sq_sqrt (show 0 ≤ delta from (sq_nonneg _).trans delta_box.1)
  unfold delta at r
  unfold small large delta
  linear_combination -r / 4

end
end PathClock.Dial
