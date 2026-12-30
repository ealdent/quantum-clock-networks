import Roots

/- **The length of a row of turning waves**, and what a damping does to it. -/
namespace Swell
open Swaps Mirror Weave Entries Reorder Relations Conjugate Shift Circular Evenly Glide Evolve Words Spin Pulled Held Roots
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- The first point of the row. -/
noncomputable def base (A : ℝ) : Right := if h : 1 / 2 < A then ⟨A, by simpa using h⟩ else ⟨1, by norm_num⟩

theorem base_eq {A : ℝ} (h : 1 / 2 < A) : (base A).1 = (A : ℂ) := by rw [base, dif_pos h]

theorem base_re {A : ℝ} (h : 1 / 2 < A) : (base A).1.re = A := by rw [base_eq h, Complex.ofReal_re]

theorem base_im (A : ℝ) : (base A).1.im = 0 := by
  rw [base]
  split_ifs
  · exact Complex.ofReal_im _
  · exact Complex.one_im

/-- The two numbers for real points. -/
noncomputable def rg (A x : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => (x + (A + 2 * N)) / (x + (A + 2 * N) - 1) * rg A x N

noncomputable def rl (A x : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => (x + (A + 2 * N)) / (x + (A + 2 * N) + 1) * rl A x N

theorem spot_base {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : (spot (base A) N).1 = ((A + 2 * N : ℝ) : ℂ) := by
  simp only [spot, base_eq h]
  push_cast
  ring

theorem gain_rg {A : ℝ} (h : 1 / 2 < A) (x : ℝ) (N : ℕ) : gain (base A) (x : ℂ) N = (rg A x N : ℂ) := by
  induction N with
  | zero => simp [gain, rg]
  | succ N ih => rw [gain, ih, spot_base h, rg]; push_cast; ring

theorem loss_rl {A : ℝ} (h : 1 / 2 < A) (x : ℝ) (N : ℕ) : loss (base A) (x : ℂ) N = (rl A x N : ℂ) := by
  induction N with
  | zero => simp [loss, rl]
  | succ N ih => rw [loss, ih, spot_base h, rl]; push_cast; ring

theorem rg_pos {A x : ℝ} (h : 1 < x + A) (N : ℕ) : 0 < rg A x N := by
  induction N with
  | zero => exact one_pos
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_pos (div_pos (by linarith) (by linarith)) ih

theorem rl_pos {A x : ℝ} (h : 1 < x + A) (N : ℕ) : 0 < rl A x N := by
  induction N with
  | zero => exact one_pos
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_pos (div_pos (by linarith) (by linarith)) ih

/-- The square of the length grows by this factor with one more wave. -/
noncomputable def step (A : ℝ) (N : ℕ) : ℝ := 2 * (N + 1) * rg A (A + 2 * N) (N + 1) / (2 * (A + 2 * N) + 1) * rl A (A + 2 * N) N

theorem step_pos {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : 0 < step A N := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := rg_pos (A := A) (x := A + 2 * N) (by linarith) (N + 1)
  have := rl_pos (A := A) (x := A + 2 * N) (by linarith) N
  rw [step]
  positivity

theorem step_turn {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : (step A N : ℂ) = Evenly.turn (base A) (spot (base A) N).1 (N + 1) * loss (base A) (spot (base A) N).1 N := by
  rw [Evenly.turn, spot_next, spot_base h, gain_rg h, loss_rl h, step]
  push_cast
  ring

theorem step_sq {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : ‖turning (base A) (N + 1)‖ ^ 2 = step A N * ‖turning (base A) N‖ ^ 2 := by
  have bar : (spot (base A) N).bar.1 = (spot (base A) N).1 := by
    show conj (spot (base A) N).1 = _
    rw [spot_base h, Complex.conj_ofReal]
  have e := row_sq (base A) N
  have c : conj (loss (base A) (spot (base A) N).1 N) = loss (base A) (spot (base A) N).1 N := by rw [spot_base h, loss_rl h, Complex.conj_ofReal]
  rw [bar, c, ← step_turn h] at e
  exact_mod_cast e

theorem no_waves (a : Right) : turning a 0 = empty := rfl

theorem row_pos {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : 0 < ‖turning (base A) N‖ := by
  induction N with
  | zero => rw [no_waves, empty_length]; exact one_pos
  | succ N ih =>
    have := step_sq h N
    have p := mul_pos (step_pos h N) (pow_pos ih 2)
    rw [← this] at p
    exact lt_of_le_of_ne (norm_nonneg _) fun z => by rw [← z] at p; norm_num at p

/-- **A damping moves the row away.** -/
theorem slide_turning (k : Ahead) (a : Right) (N : ℕ) : slide k (turning a N) = turning (shifted k a) N := by
  induction N with
  | zero => exact move_vac k
  | succ N ih =>
    have e : spot (shifted k a) N = shifted k (spot a N) := Subtype.ext (by simp only [spot, shifted]; ring)
    show slide k (uu (on (fun c d => create c d (spot a N)) (turning a N))) = uu (on (fun c d => create c d (spot (shifted k a) N)) (turning (shifted k a) N))
    have m : ∀ c d, slide k (create c d (spot a N) (turning a N)) = create c d (shifted k (spot a N)) (slide k (turning a N)) := fun c d => move_entry k c d _ _
    simp only [uu, on, map_add, map_sub, map_smul, m, ih, e]

theorem slide_base {A k : ℝ} (h : 1 / 2 < A) (hk : 0 ≤ k) (N : ℕ) : slide (ahead k hk) (turning (base A) N) = turning (base (A + k)) N := by
  rw [slide_turning]
  congr 1
  refine Subtype.ext ?_
  show (base A).1 + (k : ℂ) = _
  rw [base_eq h, base_eq (by linarith)]
  push_cast
  rfl

theorem rg_shift {A k x : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (hx : 1 ≤ x) (N : ℕ) : rg A x N ≤ (1 + 2 * k / A ^ 2) ^ N * rg (A + k) (x + k) N := by
  induction N with
  | zero => simp [rg]
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have A2 : 0 < A ^ 2 := by positivity
    rw [rg, rg, pow_succ]
    have one : (x + (A + 2 * N)) / (x + (A + 2 * N) - 1) ≤ (1 + 2 * k / A ^ 2) * ((x + k + (A + k + 2 * N)) / (x + k + (A + k + 2 * N) - 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      have : 2 * k ≤ 2 * k / A ^ 2 * ((x + k + (A + k + 2 * N)) * (x + (A + 2 * N) - 1)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ A2]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        nlinarith
      nlinarith
    calc _ ≤ (1 + 2 * k / A ^ 2) * ((x + k + (A + k + 2 * N)) / (x + k + (A + k + 2 * N) - 1)) * ((1 + 2 * k / A ^ 2) ^ N * rg (A + k) (x + k) N) :=
          mul_le_mul one ih (rg_pos (by linarith) N).le (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith)))
      _ = _ := by ring

theorem rl_shift {A k x : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (hx : 1 ≤ x) (N : ℕ) : rl A x N ≤ rl (A + k) (x + k) N := by
  induction N with
  | zero => simp [rl]
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [rl, rl]
    refine mul_le_mul ?_ ih (rl_pos (by linarith) N).le (div_nonneg (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem step_shift {A k ν : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) {N : ℕ} (hN : ((N + 1 : ℕ) : ℝ) ≤ ν * A) : step A N ≤ Real.exp (2 * k * (ν + 1) / A) * step (A + k) N := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have A0 : 0 < A := by linarith
  have g := rg_shift hA hk (x := A + 2 * N) (by linarith) (N + 1)
  have l := rl_shift hA hk (x := A + 2 * N) (by linarith) N
  rw [show A + 2 * (N : ℝ) + k = A + k + 2 * N by ring] at g l
  have g0 := (rg_pos (A := A + k) (x := A + k + 2 * N) (by linarith) (N + 1)).le
  have l0 := (rl_pos (A := A) (x := A + 2 * N) (by linarith) N).le
  have l0' := (rl_pos (A := A + k) (x := A + k + 2 * N) (by linarith) N).le
  have d : 1 / (2 * (A + 2 * N) + 1) ≤ (1 + 2 * k / A) * (1 / (2 * (A + k + 2 * N) + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    have : 2 * k ≤ 2 * k / A * (2 * (A + 2 * N) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ A0]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have ex : (1 + 2 * k / A ^ 2) ^ (N + 1) * (1 + 2 * k / A) ≤ Real.exp (2 * k * (ν + 1) / A) := by
    have e1 : (1 + 2 * k / A ^ 2) ^ (N + 1) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * (2 * k / A ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * k / A ^ 2)]) _
    have e2 : 1 + 2 * k / A ≤ Real.exp (2 * k / A) := by linarith [Real.add_one_le_exp (2 * k / A)]
    refine (mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : ((N + 1 : ℕ) : ℝ) * (2 * k / A ^ 2) ≤ ν * A * (2 * k / A ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have e : ν * A * (2 * k / A ^ 2) = 2 * k * ν / A := by field_simp
    rw [e] at this
    calc _ ≤ 2 * k * ν / A + 2 * k / A := by linarith
      _ = _ := by ring
  calc step A N = 2 * (N + 1) * rg A (A + 2 * N) (N + 1) * (1 / (2 * (A + 2 * N) + 1)) * rl A (A + 2 * N) N := by rw [step]; ring
    _ ≤ 2 * (N + 1) * ((1 + 2 * k / A ^ 2) ^ (N + 1) * rg (A + k) (A + k + 2 * N) (N + 1)) * ((1 + 2 * k / A) * (1 / (2 * (A + k + 2 * N) + 1))) * rl (A + k) (A + k + 2 * N) N := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity)) d (by positivity) (by positivity)) l l0 (by positivity)
    _ = ((1 + 2 * k / A ^ 2) ^ (N + 1) * (1 + 2 * k / A)) * step (A + k) N := by rw [step]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ex (step_pos (by linarith) N).le

/-- **A damping makes the row shorter only by a fixed factor**, for all rows whose number of waves is at most a multiple of their distance. -/
theorem shift_norm {A k ν : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (ν0 : 0 ≤ ν) (N : ℕ) (hN : (N : ℝ) ≤ ν * A) : ‖turning (base A) N‖ ≤ Real.exp (k * (ν + 1) * ν) * ‖turning (base (A + k)) N‖ := by
  have A0 : 0 < A := by linarith
  have sq : ‖turning (base A) N‖ ^ 2 ≤ Real.exp (N * (2 * k * (ν + 1) / A)) * ‖turning (base (A + k)) N‖ ^ 2 := by
    induction N with
    | zero => rw [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, no_waves, no_waves]
    | succ N ih =>
      rw [step_sq (by linarith), step_sq (by linarith)]
      have i := ih (le_trans (by push_cast; linarith) hN)
      have s := step_shift hA hk hN
      calc _ ≤ Real.exp (2 * k * (ν + 1) / A) * step (A + k) N * (Real.exp (N * (2 * k * (ν + 1) / A)) * ‖turning (base (A + k)) N‖ ^ 2) :=
            mul_le_mul s i (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (step_pos (by linarith) N).le)
        _ = Real.exp (2 * k * (ν + 1) / A) * Real.exp (N * (2 * k * (ν + 1) / A)) * (step (A + k) N * ‖turning (base (A + k)) N‖ ^ 2) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          push_cast
          ring
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  refine sq.trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ A0]
  push_cast
  have := mul_le_mul_of_nonneg_right hN (show 0 ≤ 2 * k * (ν + 1) by positivity)
  linarith

#print axioms base_eq
#print axioms base_re
#print axioms base_im
#print axioms spot_base
#print axioms gain_rg
#print axioms loss_rl
#print axioms rg_pos
#print axioms rl_pos
#print axioms step_pos
#print axioms step_turn
#print axioms step_sq
#print axioms no_waves
#print axioms row_pos
#print axioms slide_turning
#print axioms slide_base
#print axioms rg_shift
#print axioms rl_shift
#print axioms step_shift
#print axioms shift_norm
end Swell
