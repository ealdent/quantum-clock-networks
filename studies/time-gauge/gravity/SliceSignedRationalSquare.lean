import SliceSignedRationalBase

/-! # Uniform remainder for the double-pole coefficients -/
noncomputable section
namespace ADM.Slice.Signed.Rational
set_option maxHeartbeats 900000
variable {x y : ℝ}

theorem diag_lin (x : ℝ) (n : ℕ) : lin x x n = ((n:ℝ)+1)*x^n := by
  simpa only [lin,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using geom_sum₂_self x (n+1)

theorem sq_lower (hb : 0 < y) (hl : y < x) (n : ℕ) :
    ((n:ℝ)+1)*x^n ≤ sq x y n := by
  have hx := hb.trans hl
  rw [← diag_lin]
  exact Finset.sum_le_sum fun k _ => mul_le_mul (lin_lower hb hl k)
    (lin_lower hb hl (n-k)) (pow_nonneg hx.le _) (lin_pos hb hl k).le

theorem sq_upper (hb : 0 < y) (hl : y < x) (n : ℕ) :
    sq x y n ≤ (x/(x-y))^2 * (((n:ℝ)+1)*x^n) := by
  have hx := hb.trans hl
  have hp := sub_pos.mpr hl
  rw [← diag_lin,lin,Finset.mul_sum]
  unfold sq
  apply Finset.sum_le_sum
  intro k _
  exact (mul_le_mul (lin_upper hb hl k) (lin_upper hb hl (n-k))
    (lin_pos hb hl _).le (by positivity)).trans_eq (by ring)

private theorem error_product (hb : 0 < y) (hl : y < x) (i k : ℕ) :
    (x/(x-y))^2 * (x^i*x^k) - lin x y i * lin x y k ≤
      (x/(x-y))^2 * (y^i*x^k + x^i*y^k) := by
  have hx := hb.trans hl
  have hp := sub_pos.mpr hl
  let A := x/(x-y)
  have hA : 0 < A := by unfold A; positivity
  calc
    _ = (A*x^i - lin x y i) * (A*x^k) + lin x y i * (A*x^k - lin x y k) := by
      unfold A; ring
    _ ≤ (A*y^i)*(A*x^k) + (A*x^i)*(A*y^k) :=
      add_le_add (mul_le_mul_of_nonneg_right (lin_error hb hl i) (by positivity))
        ((mul_le_mul_of_nonneg_left (lin_error hb hl k) (lin_pos hb hl _).le).trans
          (mul_le_mul_of_nonneg_right (lin_upper hb hl i) (by positivity)))
    _ = _ := by unfold A; ring

/-- The double pole has a linearly growing leading term. Both cross
terms sum to single poles and lose this linear factor. -/
theorem sq_error (hb : 0 < y) (hl : y < x) (n : ℕ) :
    (x/(x-y))^2 * (((n:ℝ)+1)*x^n) - sq x y n ≤ 2*(x/(x-y))^3*x^n := by
  have hs : (x/(x-y))^2 * lin x x n - sq x y n ≤
      (x/(x-y))^2 * (lin y x n + lin x y n) := by
    unfold lin
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,sq,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => error_product hb hl k (n-k)
  rw [diag_lin,lin_comm y x] at hs
  refine hs.trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (lin_upper hb hl n) (lin_upper hb hl n)) (sq_nonneg _)).trans_eq (by ring)

#print axioms sq_lower
#print axioms sq_upper
#print axioms sq_error
end ADM.Slice.Signed.Rational
