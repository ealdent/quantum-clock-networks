import SplitMomentFourBound

/-! # Summing ordered operator products with the square-root normalization -/
noncomputable section
namespace ADM.Split.Moment.Four
open SplitLimit Finset
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {n : ℕ} {E : Type} [Ring E] [Algebra ℂ E]

omit [Algebra ℂ E] in
private theorem expand_sum (f : Site n → E) :
    (∑ x, f x) * (∑ x, f x) * (∑ x, f x) * (∑ x, f x) =
      ∑ x, ∑ y, ∑ z, ∑ w, f x * f y * f z * f w := by
  have he : (∑ x, f x) * (∑ x, f x) * (∑ x, f x) =
      ∑ x, ∑ y, ∑ z, f x * f y * f z := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [he]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

def weighted (a : Site n → ℂ) (U : Site n → E) : E := ∑ s, a s • U s

theorem weighted_four (L : E →ₗ[ℂ] ℂ) (a : Site n → ℂ) (U : Site n → E) :
    L (weighted a U * weighted a U * weighted a U * weighted a U) =
       ∑ x, ∑ y, ∑ z, ∑ w, a x * (a y * (a z * (a w * L (U x * U y * U z * U w)))) := by
  rw [weighted,expand_sum]
  simp only [map_sum,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def normalized (a : Site n → ℂ) (U : Site n → E) : E :=
  (Real.sqrt (count n) : ℂ)⁻¹ • weighted a U

theorem normalization (n : ℕ) :
    ‖(Real.sqrt (count n) : ℂ)⁻¹‖^4 = ((count n)^2)⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (count_pos n).le]

theorem normalized_four (L : E →ₗ[ℂ] ℂ) (a : Site n → ℂ) (U : Site n → E) :
    ‖L (normalized a U * normalized a U * normalized a U * normalized a U)‖ =
      ((count n)^2)⁻¹ * ‖L (weighted a U * weighted a U * weighted a U * weighted a U)‖ := by
  simp only [normalized,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,norm_mul]
  rw [←normalization]
  ring

/-- Both the isolated contribution and the complementary contribution
have total size at most a constant times the square of the site count. -/
theorem fourth (L : E →ₗ[ℂ] ℂ) (a : Site n → ℂ) (U : Site n → E) {C M : ℝ}
    (hC : 0 ≤ C) (ha : ∀ s, ‖a s‖ ≤ M)
    (h : Controlled (fun x y z w => L (U x * U y * U z * U w)) C) :
    ‖L (normalized a U * normalized a U * normalized a U * normalized a U)‖ ≤
      (3 * 9^3 * 25^3 + 1) * (M^4 * C) := by
  rw [normalized_four,weighted_four]
  have hh := (h.weight ha).bound (by positivity)
  have hn := count_pos n
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((count n)^2)⁻¹)).trans_eq ?_
  field_simp

#print axioms weighted_four
#print axioms normalization
#print axioms normalized_four
#print axioms fourth
end ADM.Split.Moment.Four
