import ClockFlow.Barrier

/-! The barrier estimate certifies all the exponentially decaying samples.
No large-energy limiting argument is needed for this direction. -/
noncomputable section
namespace ClockFlow.Local
open Module Real Support Waves
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Family E} {s : ℝ} {u v y h : E} {L : Law E}

theorem high (p : 0 < s) (n : ℕ) :
    sample s n ≤ sample s n ^ 2 - s^2 - (n:ℝ)^2 := by
  unfold sample
  have hn := Nat.cast_nonneg (α := ℝ) n
  nlinarith

theorem on_left {n : ℕ} (M : L.Weight n) (p : 0 < s) (a : M.G u = u)
    (q : L.square y h) (eq : h+(sample s n^2-s^2) • y = u) :
    sample s n * ‖M.G y‖ ≤ ‖u‖ := by
  have d : inner ℝ (M.G y) (M.G h) + (sample s n^2-s^2)*‖M.G y‖^2 =
      inner ℝ (M.G y) u := by
    have b := congrArg M.G eq
    rw [map_add,map_smul,a] at b
    conv_rhs => rw [← b,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rcases (norm_nonneg (M.G y)).eq_or_lt with z|z
  · rw [← z,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ z
  linarith [M.bound q,real_inner_le_norm (M.G y) u,
    mul_le_mul_of_nonneg_right (high p n) (sq_nonneg ‖M.G y‖)]

theorem through {n : ℕ} (M : L.Weight n) (p : 0 < s) (a : M.G u = u)
    (b : M.G v = exp n • v) (q : L.square y h) (eq : h+(sample s n^2-s^2) • y = u) :
    |sample s n * inner ℝ y v| ≤ (‖u‖*‖v‖)*exp (-1)^n := by
  have z : 0 < sample s n := by unfold sample; positivity
  have d : inner ℝ y v = exp (-1)^n * inner ℝ (M.G y) v := by
    rw [M.symm,b,real_inner_smul_right,← mul_assoc,← exp_nat_mul,← exp_add]
    simp
  rw [d,abs_mul,abs_of_pos z,abs_mul,abs_of_pos (by positivity : 0 < exp (-1)^n)]
  have j := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (M.G y) v) z.le
  rw [← mul_assoc] at j
  have k := j.trans (mul_le_mul_of_nonneg_right (on_left M p a q eq) (norm_nonneg v))
  linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ exp (-1)^n)]

theorem all_samples (R : Resolvent C s u v) (p : 0 < s)
    (image : ∀ n, L.square (R.y n) (R.image n))
    (valid : ∀ n : ℕ, ∃ M : L.Weight n, M.G u = u ∧ M.G v = exp n • v) :
    R.decay := by
  intro z hz
  refine ⟨‖u‖ * ‖v‖,fun n => ?_⟩
  obtain ⟨M,a,b⟩ := valid n
  exact (through M p a b (image n) (R.solve n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hz.1.le _) (by positivity))

end ClockFlow.Local
