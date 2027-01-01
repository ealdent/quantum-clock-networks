import SplitSqueezeOptimizeBase

/-! # Explicit widths achieving the prescribed-strength scale within a factor of two -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit Filter FlatPair
open scoped Topology
set_option maxHeartbeats 770000
set_option maxRecDepth 2400
variable {n : ℕ} {d r η : ℝ}

theorem bestRatio_pos (n : ℕ) (hη : 0 < η) : 0 < bestRatio n η := by
  unfold bestRatio
  positivity

theorem bestWidth_pos (n : ℕ) (hη : 0 < η) : 0 < bestWidth n η :=
  Real.sqrt_pos.mpr (div_pos hη (bestRatio_pos n hη))

theorem best_product (n : ℕ) (hη : 0 < η) : bestWidth n η ^ 2 * bestRatio n η = η := by
  have hr := bestRatio_pos n hη
  rw [bestWidth,Real.sq_sqrt (div_pos hη hr).le,div_mul_cancel₀ _ hr.ne']

theorem best_density (n : ℕ) (hη : 0 < η) :
    density n (bestWidth n η) = (η * ((n+1:ℕ):ℝ)^2) / (1 + η * ((n+1:ℕ):ℝ)^2) := by
  have h := scaled_product n (best_product n hη)
  rw [bestRatio,mul_div_cancel_left₀ _ (by positivity)] at h
  exact (eq_div_iff (by positivity)).mpr h

theorem best_density_lt_one (n : ℕ) (hη : 0 < η) : density n (bestWidth n η) < 1 := by
  rw [best_density n hη,div_lt_one (by positivity)]
  exact lt_add_of_pos_left _ zero_lt_one

private theorem upper {x y : ℝ} (hy : 0 < y) (h : y * (1 - x) = 1) :
    ((1+x^3)/y + y * (1+x^4)) + (2*x + x^2 + x^4) = 2*y := by
  have he : y⁻¹ = 1-x := by
    rw [←one_div,div_eq_iff hy.ne']
    exact (mul_comm _ _).trans h |>.symm
  rw [div_eq_mul_inv,he]
  linear_combination -(1+x+x^2+x^3) * h

theorem best_identity (n : ℕ) (hη : 0 < η) :
    let x := density n (bestWidth n η)
    size n (bestWidth n η) (bestRatio n η) / η + rate n * (2*x + x^2 + x^4) =
      2 * speed n η := by
  dsimp only
  rw [scaled_size n (bestWidth_pos n hη).ne' (bestRatio_pos n hη) (best_product n hη),
    bestRatio,mul_div_cancel_left₀ _ (by positivity),←mul_add]
  have h : (1 + η * ((n+1:ℕ):ℝ)^2) * (1 - density n (bestWidth n η)) = 1 := by
    rw [best_density n hη,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  rw [upper (by positivity) h,speed,mul_left_comm]

theorem best_bound (n : ℕ) (hη : 0 < η) :
    size n (bestWidth n η) (bestRatio n η) / η ≤ 2 * speed n η := by
  have hx := density_nonneg n (bestWidth n η)
  exact (le_add_of_nonneg_right (mul_nonneg (rate_pos n).le
    (show 0 ≤ 2 * density n (bestWidth n η) + density n (bestWidth n η)^2 +
      density n (bestWidth n η)^4 by positivity))).trans_eq (best_identity n hη)

theorem best_bounds (n : ℕ) (hη : 0 < η) :
    speed n η ≤ size n (bestWidth n η) (bestRatio n η) / η ∧
    size n (bestWidth n η) (bestRatio n η) / η ≤ 2 * speed n η :=
  ⟨speed_le n (bestWidth_pos n hη) (bestRatio_pos n hη) (best_product n hη),best_bound n hη⟩

theorem best_compare (n : ℕ) (hd : 0 < d) (hr : 0 < r) (h : d^2 * r = η) :
    size n (bestWidth n η) (bestRatio n η) ≤ 2 * size n d r := by
  have hη : 0 < η := h ▸ mul_pos (sq_pos_of_pos hd) hr
  have he := (best_bound n hη).trans
    (mul_le_mul_of_nonneg_left (speed_le n hd hr h) (by norm_num))
  rw [←mul_div_assoc] at he
  exact (div_le_div_iff_of_pos_right hη).mp he

#print axioms bestRatio_pos
#print axioms bestWidth_pos
#print axioms best_product
#print axioms best_density
#print axioms best_density_lt_one
#print axioms best_identity
#print axioms best_bound
#print axioms best_bounds
#print axioms best_compare
end ADM.Split.Squeeze.Band
