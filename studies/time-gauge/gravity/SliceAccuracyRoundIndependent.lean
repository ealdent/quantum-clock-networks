import SliceAccuracyRoundRoot

/-! # A small cross-product bound gives independent ranges -/
noncomputable section
namespace ADM.Slice.Accuracy.Round
open Finset
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type*} [NormedRing R]
  {F Z : ι → R} {η : ℝ} {W : R}

/-- No nontrivial cancellation among the ranges. This elementary estimate
requires no positivity, and applies to operator-valued columns. -/
theorem independent (hη : 0 ≤ η) (hc : (Fintype.card ι : ℝ) * η < 1)
    (hx : ∀ i j, i ≠ j → ‖F i * F j‖ ≤ η)
    (hz : ∀ i, F i * Z i = Z i) (hs : ∑ i, Z i = 0) : ∀ i, Z i = 0 := by
  have hi (i : ι) : ‖Z i‖ ≤ η * ∑ j, ‖Z j‖ := by
    have he : (∑ j ∈ univ.erase i, F i * Z j) + F i * Z i = 0 := by
      rw [sum_erase_add _ _ (mem_univ i),← mul_sum,hs,mul_zero]
    rw [hz i,add_eq_zero_iff_eq_neg] at he
    calc
      ‖Z i‖ = ‖∑ j ∈ univ.erase i, F i * Z j‖ := by rw [he,norm_neg]
      _ ≤ ∑ j ∈ univ.erase i, ‖F i * Z j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ univ.erase i, η * ‖Z j‖ := by
        refine sum_le_sum fun j hj => ?_
        have hj' : i ≠ j := Ne.symm (mem_erase.mp hj).1
        calc
          _ = ‖F i * F j * Z j‖ := by rw [mul_assoc,hz]
          _ ≤ ‖F i * F j‖ * ‖Z j‖ := norm_mul_le _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (hx i j hj') (norm_nonneg _)
      _ ≤ ∑ j, η * ‖Z j‖ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => mul_nonneg hη (norm_nonneg _)
      _ = _ := by rw [mul_sum]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hh
  have hsum : ∑ i, ‖Z i‖ ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left h hc)
  intro i
  exact norm_le_zero_iff.mp ((hi i).trans ((mul_nonpos_of_nonneg_of_nonpos hη hsum)))

/-- Normalize the whole finite family at once. Linear independence of the
ranges forces the exact diagonal law, even though W need not commute with
an individual projection. -/
theorem inverse_blocks (hη : 0 ≤ η) (hc : (Fintype.card ι : ℝ) * η < 1)
    (hx : ∀ i j, i ≠ j → ‖F i * F j‖ ≤ η)
    (hi : ∀ i, F i * F i = F i) (hw : (∑ i, F i) * W * W = 1) (i j : ι) :
    F i * W * W * F j = if i = j then F i else 0 := by
  let Z (k : ι) := F k * W * W * F j - (if k = j then F k else 0)
  have hz (k : ι) : F k * Z k = Z k := by
    by_cases he : k = j
    · simp only [Z,if_pos he,mul_sub,← mul_assoc,hi]
    · simp only [Z,if_neg he,mul_sub,← mul_assoc,hi,mul_zero]
  have hs : ∑ k, Z k = 0 := by
    simp only [Z,sum_sub_distrib,← sum_mul,hw,one_mul,sum_ite_eq',mem_univ,if_true,sub_self]
  exact sub_eq_zero.mp (independent hη hc hx hz hs i)

theorem sandwich_products (hη : 0 ≤ η) (hc : (Fintype.card ι : ℝ) * η < 1)
    (hx : ∀ i j, i ≠ j → ‖F i * F j‖ ≤ η)
    (hi : ∀ i, F i * F i = F i) (hw : (∑ i, F i) * W * W = 1) (i j : ι) :
    (W * F i * W) * (W * F j * W) = if i = j then W * F i * W else 0 := by
  rw [show (W * F i * W) * (W * F j * W) =
    W * (F i * W * W * F j) * W by simp only [mul_assoc],inverse_blocks hη hc hx hi hw]
  split <;> simp

#print axioms independent
#print axioms inverse_blocks
#print axioms sandwich_products
end ADM.Slice.Accuracy.Round
