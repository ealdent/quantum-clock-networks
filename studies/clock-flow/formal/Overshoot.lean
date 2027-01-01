import ClockFlow.Discount

/-! Charging an excess to a loss of squared projection norm. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

def excess (m : ℕ) (i : ι) := max 0 (H.diff m i i (m+1))

theorem excess_pos (m : ℕ) (i : ι) : 0 ≤ H.excess m i := le_max_left _ _

def stable (i : ι) := ∀ n, ‖H.v i n‖ = ‖H.v i 0‖

variable {H} {i : ι}

theorem stable.upper (o : H.stable i) (m : ℕ) :
    H.excess m i ≤ ‖H.fit m i‖ * ‖H.v i 0‖ := by
  apply max_le (by positivity)
  rw [diff,H.fit_first]
  apply (sub_le_self _ (mul_nonneg (pow_pos H.pos _).le (sq_nonneg _))).trans
  simpa only [o _] using real_inner_le_norm (H.fit m i) (H.v i (m+1))

theorem stable.next (o : H.stable i) (m : ℕ) :
    H.excess m i ≤ H.drop m i * ‖H.v i 0‖ + q*H.excess (m+1) i := by
  apply max_le (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg H.pos.le (H.excess_pos _ _)))
  have c : H.diff m i i (m+1) ≤ H.drop m i * ‖H.v i 0‖ + H.diff (m+1) i i (m+1) := by
    rw [diff,diff,H.fit_first,H.fit_first]
    have h := real_inner_le_norm (H.fit m i-H.fit (m+1) i) (H.v i (m+1))
    rw [inner_sub_left,o] at h
    have w := mul_nonneg (pow_pos H.pos (m+1)).le (sq_nonneg (H.drop m i))
    rw [H.drop_eq] at w
    unfold drop
    linarith
  exact c.trans (add_le_add le_rfl (H.squeeze _ _ _ le_rfl))

theorem stable.charge (o : H.stable i) (m : ℕ) :
    (1-q)*H.excess m i ^2 ≤
    ‖H.v i 0‖^2*(H.energy m i-H.energy (m+1) i)+q*(1-q)*H.excess (m+1) i ^2 := by
  have w := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (H.excess_pos _ _) (o.next m) 2) (sub_nonneg.mpr H.small.le)
  rw [← H.drop_eq]
  linarith only [w,mul_nonneg H.pos.le
    (sq_nonneg (H.drop m i * ‖H.v i 0‖-(1-q)*H.excess (m+1) i))]

end ClockFlow.Prediction.Family
