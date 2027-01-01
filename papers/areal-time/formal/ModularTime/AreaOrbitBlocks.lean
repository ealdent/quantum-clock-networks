import ModularTime.AreaOrbitTaylor

/-! Choice of covariance weights across blocks. The last estimate
combines the bounds for all blocks in one dual measurement. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1100000
variable {ι : Type*} {r : Finset ι} {s u v : ι → ℝ}

theorem block_allocation (hr : r.Nonempty) (hs : ∀ j ∈ r, 0 < s j) :
    ∃ u : ι → ℝ, (∀ j ∈ r, 0 < u j) ∧
    (∑ j ∈ r, 1/u j) = 1 ∧ (∑ j ∈ r, u j*s j) = (∑ j ∈ r, √(s j))^2 := by
  let A := ∑ j ∈ r, √(s j)
  have h : 0 < A := sum_pos (fun j hj => sqrt_pos.mpr (hs j hj)) hr
  refine ⟨fun j => A/√(s j),fun j hj => div_pos h (sqrt_pos.mpr (hs j hj)),?_,?_⟩
  · calc
      _ = ∑ j ∈ r, √(s j)/A := sum_congr rfl fun j _ => by rw [one_div,inv_div]
      _ = 1 := by rw [← sum_div];exact div_self h.ne'
  calc
    _ = ∑ j ∈ r, A*√(s j) := by
      refine sum_congr rfl fun j hj => ?_
      have hp := sqrt_pos.mpr (hs j hj)
      rw [div_mul_eq_mul_div,div_eq_iff hp.ne',mul_assoc,← sq,sq_sqrt (hs j hj).le]
    _ = _ := by rw [← mul_sum,sq]

theorem block_dual {z : ι → ℂ} {C : ℝ} (hu : ∀ j ∈ r, 0 < u j)
    (hv : ∀ j ∈ r, 0 ≤ v j) (hi : ∑ j ∈ r, 1/u j = 1)
    (h : ∀ j ∈ r, ‖z j‖ ≤ √(v j/u j)*C) :
    ‖∑ j ∈ r, z j‖^2 ≤ C^2*(∑ j ∈ r, v j) := by
  have he (j : ι) (hj : j ∈ r) :
      √(v j/u j)*C = √(1/u j)*(C*√(v j)) := by
    rw [Real.sqrt_div (hv j hj),Real.sqrt_div zero_le_one,Real.sqrt_one]
    ring
  have h0 := (norm_sum_le r z).trans
    (sum_le_sum (s:=r) (fun j hj => (h j hj).trans_eq (he j hj)))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h0 2)
  apply le_trans (sum_mul_sq_le_sq_mul_sq r _ _)
  have h1 : (∑ j ∈ r, √(1/u j)^2) = 1 :=
    (sum_congr rfl fun j hj => sq_sqrt (one_div_nonneg.mpr (hu j hj).le)).trans hi
  rw [h1,one_mul,mul_sum]
  exact sum_le_sum fun j hj => by rw [mul_pow,sq_sqrt (hv j hj)]

theorem column_cost {b c : ℝ} (hb : 0 ≤ b) (hc : |c| ≤ 1) :
    (∑' n : ℕ, b*((1:ℝ)/2)^n*(c^n)^2) ≤ 2*b := by
  have h : 0 ≤ c^2/2 := by positivity
  have h1 : c^2/2 ≤ 1/2 := by nlinarith only [sq_abs c,abs_nonneg c,hc]
  have h2 : c^2/2 < 1 := by linarith
  have he (n : ℕ) : b*((1:ℝ)/2)^n*(c^n)^2 = b*(c^2/2)^n := by
    rw [div_pow,div_pow,one_pow,← pow_mul,mul_comm n,pow_mul]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_lt_one h h2,← div_eq_mul_inv,
    div_le_iff₀ (by linarith only [h2])]
  linarith only [mul_le_mul_of_nonneg_left h1 hb]

end ModularTime.Gowdy.Typical
