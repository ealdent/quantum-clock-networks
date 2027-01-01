import ModularTime.AreaOrbitAverage

/-! The adjoint of a sum of lowering transitions costs only one
extra diagonal term. Cross terms agree, even on an entangled input.
Thus the statistical noise need not be multiplied by the path speed. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Finset ι}

theorem adjoint_sum (A B : ι → H →ₗ[ℝ] H) (c : ι → ℝ)
    (ha : ∀ i ∈ s, ∀ x y, ⟪B i x,y⟫_ℝ = ⟪x,A i y⟫_ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, A i (B j x) = B j (A i x))
    (hb : ∀ i ∈ s, ∀ x, ‖B i x‖^2 ≤ c i * ‖x‖^2)
    (z : H) :
    ‖∑ i ∈ s, B i z‖^2 ≤ ‖∑ i ∈ s, A i z‖^2 + (∑ i ∈ s, c i)*‖z‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (∑ i ∈ s, A i z),
    sum_inner,sum_inner,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [inner_sum,inner_sum]
  have he : c i * ‖z‖^2 = ∑ j ∈ s, if i=j then c i * ‖z‖^2 else 0 := by simp [hi]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact (hb i hi z).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [if_neg h,add_zero,ha i hi,hc i hi j hj h,real_inner_comm _ z,ha j hj]

omit [InnerProductSpace ℝ H] in
theorem one_frequency (V : ι → H) {q : ℝ} (e : ι → ℝ)
    (h : ∀ i ∈ s, ‖V i‖^2 ≤ q^2*e i) :
    ‖∑ i ∈ s, V i‖^2 ≤ (s.card:ℝ)*q^2*(∑ i ∈ s, e i) := by
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖V i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ V) 2).trans (h1.trans ?_)
  rw [mul_assoc, mul_sum s e (q^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

end ModularTime.Gowdy.Typical
