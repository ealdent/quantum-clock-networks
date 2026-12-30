import TorusFluctODEBase

/-! # Vacuum initial data, coefficient identities and bounds for the exact solution -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

theorem elapsed_deriv (a t : ℝ) : HasDerivAt (elapsed a) (lambda a t) t := by
  have h := (((((hasDerivAt_id' t).const_mul 3).neg.exp).const_sub 1).const_mul a).div_const 3
  apply h.congr_deriv
  simp only [Pi.neg_apply, lambda]
  ring

theorem solution_initial (a : ℝ) (n m : ℕ) :
    solution a n m 0 = if n = 0 ∧ m = 0 then 1 else 0 := by
  cases n <;> cases m <;> simp [solution, elapsed, w, c]

theorem d_zero : d 0 = 0 := by simp [d]

theorem d_succ (n : ℕ) : d (n + 1) = b n := by
  unfold d b
  push_cast
  congr 2
  ring

theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

theorem b_le (n : ℕ) : b n ≤ (n:ℝ) + 1 := by
  unfold b
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]⟩

theorem d_bounds (n : ℕ) : 0 ≤ d n ∧ d n ≤ (n:ℝ) := by
  cases n with
  | zero => simp [d_zero]
  | succ n =>
    rw [d_succ, Nat.cast_succ]
    exact ⟨(b_pos n).le, b_le n⟩

theorem c_bounds (n : ℕ) : 0 < c n ∧ c n ≤ 1 := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [c]
    have hn := ih.1
    refine ⟨by positivity, mul_le_one₀ ih.2 (Real.sqrt_nonneg _) ?_⟩
    rw [Real.sqrt_le_iff, one_pow, div_le_iff₀ (by positivity)]
    exact ⟨by norm_num, by linarith⟩

theorem b_mul_c_succ (n : ℕ) :
    b n * c (n+1) = ((n:ℝ) + 1/2) * c n := by
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  have hq : 0 < 2*(n:ℝ)+2 := by positivity
  have hroot := (Real.sqrt_pos.mpr hq).ne'
  rw [c, b, Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
  field_simp
  nlinarith [congrArg (fun z => z * c n) (Real.sq_sqrt hp.le)]

theorem d_mul_c_pred (n : ℕ) : d n * c (n-1) = (n:ℝ) * c n := by
  cases n with
  | zero => simp [d_zero]
  | succ n =>
    have hp : 0 < 2*(n:ℝ)+1 := by positivity
    have hq : 0 < 2*(n:ℝ)+2 := by positivity
    have hroot := (Real.sqrt_pos.mpr hq).ne'
    rw [d_succ, Nat.succ_sub_one, c, b, Real.sqrt_mul hp.le, Real.sqrt_div hp.le,
      Nat.cast_succ]
    field_simp
    rw [Real.sq_sqrt (by positivity)]

theorem w_denom_ne (x : ℝ) : 1 + Complex.I * (x:ℂ) ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

theorem w_im (x : ℝ) : (w x).im = x / (1 + x ^ 2) := by
  simp [w, Complex.div_im, Complex.normSq_apply, pow_two]

theorem norm_w_le (x : ℝ) : ‖w x‖ ≤ 1 := by
  rw [w, norm_div, norm_mul, Complex.norm_I, one_mul,
    div_le_iff₀ (norm_pos_iff.mpr (w_denom_ne x)), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem solution_bound (a : ℝ) (n m : ℕ) (t : ℝ) : ‖solution a n m t‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + elapsed a t ^ 2) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + elapsed a t ^ 2 by nlinarith)
  simp only [solution, norm_div, norm_mul, norm_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_bounds n).1,
    abs_of_pos (c_bounds m).1, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_iff₀ (zero_lt_one.trans_le hs), one_mul]
  refine le_trans ?_ hs
  refine mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (c_bounds n).2 (c_bounds m).1.le
    (c_bounds m).2) (by positivity) ?_) (by positivity) ?_
  all_goals exact pow_le_one₀ (norm_nonneg _) (norm_w_le _)

#print axioms elapsed_deriv
#print axioms solution_initial
#print axioms b_mul_c_succ
#print axioms d_mul_c_pred
#print axioms solution_bound

end ADM.Quantum.Osgood.Fluct
