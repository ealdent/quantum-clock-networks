import ModularTime.AreaMarkCharge

/-! Cost of changing a transported Gram entry. This proof retains
the outcome label of every radial component. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1100000

variable {I : Type*} [Fintype I] [DecidableEq I] {R : Matrix I I ℂ}

theorem entry_sum (hr : R.PosSemidef) (i j : I) :
    2*‖R i j‖ ≤ (R i i).re + (R j j).re := by
  have h := congrFun (congrFun (equal_gram hr) i) j
  rw [Matrix.mul_apply] at h
  rw [← h,← column_sum hr,← column_sum hr]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [conjTranspose_apply,norm_mul,norm_star]
  nlinarith [sq_nonneg (‖CFC.sqrt R k i‖-‖CFC.sqrt R k j‖)]

theorem entry_shift {a t k : ℝ} (ha : allowed a t) (hr : R.PosSemidef)
    (hk : 0 ≤ k) (i j : I) :
    ‖R i j-rotate (k*t)*R i j‖ ≤
      k/8 * (price a t * (R i i).re + price a t * (R j j).re) := by
  have h := rotate_difference (k*t)
  rw [abs_mul,abs_of_nonneg hk] at h
  rw [show R i j - rotate (k*t)*R i j = (1-rotate (k*t))*R i j by ring,norm_mul]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  have hh := mul_le_mul (price_abs ha) (entry_sum hr i j)
    (by positivity) (price_pos ha)
  nlinarith only [mul_le_mul_of_nonneg_left hh hk]

variable {S T : Type*} [Fintype S] [Fintype T]
  {B : T → S → Matrix I I ℂ} {a : T → ℝ} {θ : T → S → ℝ}

def initial (B : T → S → Matrix I I ℂ) (i j : I) : ℂ :=
  ∑ l, ∑ s, B l s i j

def finalEntry (B : T → S → Matrix I I ℂ) (θ : T → S → ℝ)
    (k : ℝ) (i j : I) (l : T) : ℂ :=
  ∑ s, rotate (k * θ l s)*B l s i j

def cost (B : T → S → Matrix I I ℂ) (a : T → ℝ) (θ : T → S → ℝ) (i : I) : ℝ :=
  ∑ l, ∑ s, price (a l) (θ l s)*(B l s i i).re

theorem cost_positive (ha : ∀ l s, allowed (a l) (θ l s)) (hb : ∀ l s, (B l s).PosSemidef)
    (i : I) : 0 ≤ cost B a θ i :=
  sum_nonneg fun l _ => sum_nonneg fun s _ =>
    mul_nonneg (price_pos (ha l s)) (real_diagonal (hb l s) i)

theorem shift_cost (ha : ∀ l s, allowed (a l) (θ l s)) (hb : ∀ l s, (B l s).PosSemidef)
    {k : ℝ} (hk : 0 ≤ k) (i j : I) :
    ‖initial B i j - ∑ l, finalEntry B θ k i j l‖ ≤
      k/8 * (cost B a θ i + cost B a θ j) := by
  rw [initial,← sum_sub_distrib,cost,cost,← sum_add_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [finalEntry,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun s _ => entry_shift (ha l s) (hb l s) hk i j)

theorem entry_cost (ha : ∀ l s, allowed (a l) (θ l s)) (hb : ∀ l s, (B l s).PosSemidef)
    {k : ℝ} (hk : 0 ≤ k) (i j : I) :
    ‖initial B i j‖ ≤ (∑ l, ‖finalEntry B θ k i j l‖) +
      k/8 * (cost B a θ i + cost B a θ j) := by
  have h := shift_cost ha hb hk i j
  linarith only [h,norm_sum_le univ (finalEntry B θ k i j),
    norm_sub_norm_le (initial B i j) (∑ l, finalEntry B θ k i j l)]

end ModularTime.Gowdy.HistoryReader.Marks
