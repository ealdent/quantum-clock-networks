import ClockFlow.NestedFit

/-! A scalar recurrence for a finite stationary forecast error.
Influence from the free end decreases by at least a factor q. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

def diff (m : ℕ) (i j : ι) (k : ℕ) :=
  inner ℝ (H.fit m i) (H.v j k)-q^k*inner ℝ (H.fit m i) (H.v j 0)

theorem balance (m : ℕ) (i j : ι) {k : ℕ} (p : k < m) :
    (1+q^2)*H.diff m i j (k+1) = q*(H.diff m i j k+H.diff m i j (k+2)) := by
  simp only [diff,pow_succ]
  linear_combination H.equation m i j k p

theorem discount (m : ℕ) (i j : ι) {k : ℕ} (p : k ≤ m) :
    (1-(q^(k+1))^2)*H.diff m i j k = q*(1-(q^k)^2)*H.diff m i j (k+1) := by
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    have a := ih (by omega)
    have b := H.balance m i j (k := k) (by omega)
    simp only [pow_succ] at a ⊢
    linear_combination q*a + (1-(q^k*q)^2)*b

theorem squeeze (m : ℕ) (i j : ι) {k : ℕ} (p : k ≤ m) :
    H.diff m i j k ≤ q * max 0 (H.diff m i j (k+1)) := by
  have b := H.discount m i j p
  have t := pow_pos H.pos k
  have v := pow_le_one₀ H.pos.le H.small.le (n := k)
  have a : 0 < 1-(q^(k+1))^2 := by
    have e := pow_lt_one₀ H.pos.le H.small (show k+1 ≠ 0 by omega)
    nlinarith [pow_pos H.pos (k+1)]
  apply le_of_mul_le_mul_left _ a
  rw [b,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg H.pos.le (show 0 ≤ 1-(q^k)^2 by nlinarith)))
  apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
  · rw [pow_succ q k]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos t H.pos).le (mul_le_of_le_one_right t.le H.small.le) 2) H.pos.le]

end ClockFlow.Prediction.Family
