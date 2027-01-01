import ModularTime.AreaOrbitPerturb

/-! Summation of phase and shear remainders without a logarithmic
loss, using the bounded range and the first moment. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1100000
variable {R L : ℝ} {s : Finset ℕ} {e : ℕ → ℝ}

theorem root_sum (hr : 0 < R) (hn : ∀ j ∈ s, 0 ≤ e j)
    (he : ∑ j ∈ s, e j ≤ R^2) :
    ∑ j ∈ s, √(e j)/j ≤ 2*R := by
  apply le_of_sq_le_sq _ (by positivity)
  have h : ∑ j ∈ s, √(e j)^2 = ∑ j ∈ s, e j :=
    sum_congr rfl fun j hj => sq_sqrt (hn j hj)
  rw [show ∑ j ∈ s, √(e j)/j = ∑ j ∈ s, √(e j)*(1/j) by
    exact sum_congr rfl fun _ _ => div_eq_mul_one_div _ _]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [h,mul_pow]
  have hw : π^2/6 ≤ 2^2 := by
    linarith only [pow_le_pow_left₀ pi_pos.le pi_le_four 2]
  rw [mul_comm ((2:ℝ)^2)]
  exact mul_le_mul he ((reciprocal s).trans hw) (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)

theorem residual_sum (hr : 0 < R) (hL : 1 ≤ L) (hs : ∀ j ∈ s, 0 < j)
    (hn : ∀ j ∈ s, 0 ≤ e j) (he : ∑ j ∈ s, e j ≤ R^2)
    {A θ η χ : ℕ → ℝ} (ha : ∀ j ∈ s, A j^2 ≤ (1+e j)^2-1)
    (hy : ∀ j ∈ s, |η j-θ j| ≤ L/j) (hc : ∀ j ∈ s, |χ j| ≤ L/j) :
    |∑ j ∈ s, residual (A j) (e j) (θ j) (η j) (χ j)| ≤ 24*L*R := by
  have hl : 0 < L := by linarith
  let y := fun j => |residual (A j) (e j) (θ j) (η j) (χ j)|
  let x := fun j : ℕ => y j/(6*L)-√(e j)/j
  have hp (j : ℕ) (hj : j ∈ s) : 0 < (j:ℝ) := by exact_mod_cast hs j hj
  have hx (j : ℕ) (_ : j ∈ s) : x j ≤ 1 := by
    unfold x y
    apply (sub_le_self _ (by positivity)).trans
    rw [div_le_one (by positivity)]
    exact (residual_cap _ _ _ _ _).trans (by linarith)
  have hd (j : ℕ) (hj : j ∈ s) : x j * j ≤ e j := by
    have hb : y j ≤ (4*e j + 6*√(e j))*(L/j) :=
      residual_order (hn j hj) (ha j hj) (hy j hj) (hc j hj)
    have hj' := hp _ hj
    unfold x
    rw [sub_mul,div_mul_cancel₀ _ hj'.ne',div_mul_eq_mul_div,sub_le_iff_le_add,
      div_le_iff₀ (by positivity)]
    rw [← mul_div_assoc,le_div_iff₀ hj'] at hb
    linarith only [hb,mul_nonneg hl.le (hn _ hj)]
  have hb := capped_sum hr hs hn he hx hd
  unfold x at hb
  rw [sum_sub_distrib,← sum_div] at hb
  have ht : (∑ j ∈ s, y j)/(6*L) ≤ 4*R := by
    linarith only [hb,root_sum hr hn he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  change ∑ j ∈ s, y j ≤ _
  linarith only [(div_le_iff₀ (show 0 < 6*L by positivity)).mp ht]

end ModularTime.Gowdy.Typical
