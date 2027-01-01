import ClockFlow.ReflectedFit

/-! Exact finite identity and a common decreasing budget. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

theorem identity {m n : ℕ} (d : m+1 = 2*n) (i : ι) :
    ‖H.reflect n (H.fit m i)‖^2 =
      2*((1+q^(2*n))*H.energy m i+H.diff m i i (m+1)) := by
  have e := H.self n (H.fit m i) (H.fit m i)
  conv_lhs at e => rw [real_inner_self_eq_norm_sq]
  conv_rhs at e => rw [reflect_def,inner_add_right,real_inner_self_eq_norm_sq]
  have u : inner ℝ (H.fit m i) (H.R n (H.fit m i)) = inner ℝ (H.fit m i) (H.v i (m+1)) := by
    have h : ∀ y, inner ℝ (H.fit m i) (H.R n y) = inner ℝ (H.R n (H.fit m i)) y :=
      fun y => (H.symmetric n _ y).symm
    have a : inner ℝ (H.R n (H.fit m i)) (H.fit m i) = inner ℝ (H.R n (H.fit m i)) (H.v i 0) :=
      project _ (H.reverse_fit d i) _
    rw [h,a,← h,H.flip _ _ _ (Nat.zero_le _),Nat.sub_zero,d]
  rw [u,d] at e
  rw [diff,H.fit_first,d]
  unfold energy
  linarith

def score (n : ℕ) (i : ι) := ‖H.reflect n (H.fit (2*n-1) i)‖^2/(2*(1+q^(2*n)))
def budget (m : ℕ) (i : ι) :=
  ‖H.v i 0‖^2*H.energy m i - q*(1-q)*H.excess m i^2

theorem score_bound {m n : ℕ} (d : m+1 = 2*n) (i : ι) :
    H.score n i ≤ H.energy m i+H.excess m i := by
  have p := H.pos
  rw [score,show 2*n-1 = m by omega,div_le_iff₀ (by positivity)]
  linarith only [H.identity d i,mul_nonneg (pow_pos p (2*n)).le (H.excess_pos m i),
    show H.diff m i i (m+1) ≤ H.excess m i from le_max_right _ _]

variable {H} {i : ι}
theorem budget_le (H : Family E ι q) (i : ι) (m : ℕ) :
    H.budget m i ≤ ‖H.v i 0‖^2*H.energy m i := by
  have p := H.pos
  have a := sub_pos.mpr H.small
  exact sub_le_self _ (by positivity)

theorem stable.funds (o : H.stable i) (m : ℕ) : 0 ≤ H.budget m i := by
  have a : q*(1-q) ≤ 1 := by nlinarith [sq_nonneg (q-1)]
  have h := pow_le_pow_left₀ (H.excess_pos _ _) (o.upper m) 2
  rw [mul_pow,mul_comm] at h
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg _) a).trans h)

theorem stable.spend (o : H.stable i) (m : ℕ) :
    H.budget (m+1) i+(1-q)^2*H.excess m i^2 ≤ H.budget m i := by
  unfold budget
  linarith only [o.charge m]

end ClockFlow.Prediction.Family
