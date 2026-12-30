import ModularTime.Swap

/-! A second copy can tighten the order comparison. The group vectors
are indexed by the outside guess, prefix, and the neighbor's answer.
The reduction from exact histories to these vectors is in ARROWS.md. -/
namespace ModularTime.Swap
open Real Finset
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem variance (x y : V) (D : V →ₗ[ℝ] V) (p q : ℝ)
    (kernel : D x = 0) (bounded : ∀ z, ‖D z‖ ≤ ‖z‖)
    (total : ‖x‖^2 = q) (prob : ‖y‖^2 = q*p)
    (proj : inner ℝ y x = ‖y‖^2) :
    ‖D y‖^2 ≤ q*p*(1-p) := by
  have u := pow_le_pow_left₀ (norm_nonneg _) (bounded (y - p • x)) 2
  rw [map_sub, map_smul, kernel, smul_zero, sub_zero, norm_sub_sq_real,
    real_inner_smul_right, proj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, total, prob] at u
  linarith only [u]

theorem survive (u v : V) (A : V →ₗ[ℝ] V) (p q : ℝ)
    (pp : 0 ≤ p) (pq : 0 ≤ q) (hu : ‖u‖^2 = q*p) (hv : ‖v‖^2 = q*p)
    (near : ‖u-v‖^2 ≤ 2*q*p*(1-p)) (ok : A u = u)
    (adjoint : ∀ a b, inner ℝ (A a) b = inner ℝ a (A b)) :
    q*p^3 ≤ ‖A v‖^2 := by
  rw [norm_sub_sq_real, hu, hv] at near
  have bound := real_inner_le_norm u (A v)
  rw [← adjoint, ok] at bound
  have low : q*p^2 ≤ ‖u‖ * ‖A v‖ := by linarith only [near,bound]
  rcases (mul_nonneg pq pp).eq_or_lt with h | h
  · rw [show q*p^3 = (q*p)*p^2 by ring, ← h, zero_mul]
    exact sq_nonneg _
  · have e := pow_le_pow_left₀ (mul_nonneg pq (sq_nonneg p)) low 2
    rw [mul_pow ‖u‖,hu] at e
    exact le_of_mul_le_mul_left (by nlinarith only [e] :
      q*p*(q*p^3) ≤ q*p*‖A v‖^2) h

/-- x and y are success probabilities. This part needs only the
commutator bound, without a copy or an exactly successful list. -/
theorem region {x y : ℝ} (hy : 0 ≤ y) (h : |√x - √y| ≤ 1/2) :
    (max 0 (√x-1/2))^2 ≤ y := by
  have k : max 0 (√x-1/2) ≤ √y := max_le (sqrt_nonneg _) (by linarith [(abs_le.mp h).2])
  simpa [sq_sqrt hy] using pow_le_pow_left₀ (le_max_left _ _) k 2

theorem universal_floor {x y : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (hy : 0 ≤ y)
    (h : |√x - √y| ≤ 1/2) : x - y ≤ 3/4 := by
  have u := region hy h
  rcases le_total (√x-1/2) 0 with a | a
  · nlinarith [sq_sqrt lo, sqrt_nonneg x]
  · rw [max_eq_right a] at u
    nlinarith [sq_sqrt lo, sqrt_nonneg x]

end
end ModularTime.Swap
