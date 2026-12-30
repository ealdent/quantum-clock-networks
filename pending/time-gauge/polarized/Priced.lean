import Turns
import Fleet

/- **The energy of the state with both polarizations.** A damping makes a row of turning waves shorter by a factor that is known at large scales. So the energy of the state is sharp, and it is `log ((α + 2 ν) / α) / 4`. -/
namespace Priced
open Swaps Mirror Weave Entries Glide Evolve Words Circular Evenly Spin Swell Turns Faithful
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- What one pair of waves gives to the length, as a logarithm. -/
noncomputable def bit (s : ℝ) : ℝ := Real.log (s ^ 2 / (s ^ 2 - 1))

theorem pair_log {A x : ℝ} (h : 1 < x + A) (N : ℕ) : Real.log (rg A x N * rl A x N) = ∑ j ∈ Finset.range N, bit (x + A + 2 * j) := by
  induction N with
  | zero => simp [rg, rl]
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have g := rg_pos h N
    have l := rl_pos h N
    have s1 : 0 < x + A + 2 * N - 1 := by linarith
    have s2 : 0 < (x + A + 2 * N) ^ 2 - 1 := by nlinarith
    have s3 : 0 < x + A + 2 * (N : ℝ) := by linarith
    have e : rg A x (N + 1) * rl A x (N + 1) = (x + A + 2 * N) ^ 2 / ((x + A + 2 * N) ^ 2 - 1) * (rg A x N * rl A x N) := by
      rw [rg, rl, show x + (A + 2 * (N : ℝ)) = x + A + 2 * N by ring]
      have : (x + A + 2 * (N : ℝ)) ^ 2 - 1 = (x + A + 2 * N - 1) * (x + A + 2 * N + 1) := by ring
      rw [this]
      field_simp
    rw [Finset.sum_range_succ, ← ih, e, Real.log_mul (by positivity) (by positivity), bit]
    ring

/-- **The factor for one more wave, as a logarithm.** -/
theorem step_log {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : Real.log (step A N) = Real.log (2 * (N + 1)) - Real.log (2 * (A + 2 * N)) + ∑ j ∈ Finset.range (N + 1), bit (2 * A + 2 * N + 2 * j) := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have x1 : 1 < A + 2 * N + A := by linarith
  have g := rg_pos x1 (N + 1)
  have l := rl_pos x1 (N + 1)
  have e : step A N = 2 * (N + 1) / (2 * (A + 2 * N)) * (rg A (A + 2 * N) (N + 1) * rl A (A + 2 * N) (N + 1)) := by
    rw [step, rl]
    have a : A + 2 * (N : ℝ) + (A + 2 * N) = 2 * (A + 2 * N) := by ring
    have : 0 < A + 2 * (N : ℝ) := by linarith
    rw [a]
    field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), pair_log x1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by congr 1; ring

/-- A shift changes these factors only a little. -/
theorem bit_shift {A k s : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (hs : 2 * A ≤ s) : |bit (s + 2 * k) - bit s| ≤ 2 * k / A ^ 3 := by
  have A0 : 0 < A := by linarith
  have s0 : 0 < s := by linarith
  have a : 0 < s ^ 2 - 1 := by nlinarith
  have b : 0 < (s + 2 * k) ^ 2 - 1 := by nlinarith
  have p : 0 < s ^ 2 / (s ^ 2 - 1) := by positivity
  have q : 0 < (s + 2 * k) ^ 2 / ((s + 2 * k) ^ 2 - 1) := by positivity
  have e : bit s - bit (s + 2 * k) = Real.log (s ^ 2 / (s ^ 2 - 1) / ((s + 2 * k) ^ 2 / ((s + 2 * k) ^ 2 - 1))) := (Real.log_div p.ne' q.ne').symm
  have v : s ^ 2 / (s ^ 2 - 1) / ((s + 2 * k) ^ 2 / ((s + 2 * k) ^ 2 - 1)) - 1 = 4 * k * (s + k) / ((s ^ 2 - 1) * (s + 2 * k) ^ 2) := by
    have : (s + 2 * k) ≠ 0 := by positivity
    field_simp
    ring
  have up : bit s - bit (s + 2 * k) ≤ 2 * k / A ^ 3 := by
    rw [e]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [v, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : A ^ 2 ≤ s ^ 2 - 1 := by nlinarith
    have h2 : 2 * A * (s + k) ≤ (s + 2 * k) ^ 2 := by nlinarith
    have : A ^ 2 * (2 * A * (s + k)) ≤ (s ^ 2 - 1) * (s + 2 * k) ^ 2 := mul_le_mul h1 h2 (by positivity) a.le
    calc 4 * k * (s + k) * A ^ 3 = 2 * k * (A ^ 2 * (2 * A * (s + k))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have low : 0 ≤ bit s - bit (s + 2 * k) := by
    rw [e]
    refine Real.log_nonneg ?_
    have : 0 ≤ 4 * k * (s + k) / ((s ^ 2 - 1) * (s + 2 * k) ^ 2) := by positivity
    linarith
  rw [abs_sub_comm, abs_of_nonneg low]
  exact up

/-- The logarithm of a sum, up to a square. -/
theorem log_near {x k m : ℝ} (x0 : 0 < x) (hk : 0 ≤ k) (hm : k ≤ m) : k / (x + m) ≤ Real.log (x + k) - Real.log x ∧ Real.log (x + k) - Real.log x ≤ k / x := by
  have y0 : 0 < x + k := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos x0 y0)
    rw [Real.log_div x0.ne' y0.ne'] at h
    have e : x / (x + k) - 1 = -(k / (x + k)) := by field_simp; ring
    have : k / (x + m) ≤ k / (x + k) := div_le_div_of_nonneg_left hk y0 (by linarith)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos y0 x0)
    rw [Real.log_div y0.ne' x0.ne'] at h
    have e : (x + k) / x - 1 = k / x := by field_simp; ring
    linarith

theorem log_pair {x A k : ℝ} (A0 : 0 < A) (hx : A ≤ x) (hk : 0 ≤ k) : |-(Real.log (x + k) - Real.log x) + k / 2 * (Real.log (x + 2) - Real.log x)| ≤ k * (k + 2) / A ^ 2 := by
  have x0 : 0 < x := by linarith
  obtain ⟨a, b⟩ := log_near x0 hk (show k ≤ k + 2 by linarith)
  obtain ⟨c, d⟩ := log_near x0 (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ k + 2 by linarith)
  have c' := mul_le_mul_of_nonneg_left c (show 0 ≤ k / 2 by linarith)
  have d' := mul_le_mul_of_nonneg_left d (show 0 ≤ k / 2 by linarith)
  have e1 : k / 2 * (2 / (x + (k + 2))) = k / (x + (k + 2)) := by field_simp
  have e2 : k / 2 * (2 / x) = k / x := by field_simp
  rw [e1] at c'
  rw [e2] at d'
  have g : k / x - k / (x + (k + 2)) ≤ k * (k + 2) / A ^ 2 := by
    have : k / x - k / (x + (k + 2)) = k * (k + 2) / (x * (x + (k + 2))) := by field_simp; ring
    rw [this]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The logarithm of the square of the length of a row. -/
noncomputable def size (A : ℝ) (N : ℕ) : ℝ := Real.log (‖turning (base A) N‖ ^ 2)

theorem size_step {A : ℝ} (h : 1 / 2 < A) (N : ℕ) : size A (N + 1) = Real.log (step A N) + size A N := by
  have := row_pos h N
  rw [size, step_sq h, Real.log_mul (step_pos h N).ne' (by positivity), size]

theorem size_zero (A : ℝ) : size A 0 = 0 := by rw [size, no_waves, empty_length, one_pow, Real.log_one]

/-- **What a damping does to the length of a row**, up to a small rest. -/
theorem size_shift {A k : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (N : ℕ) : |size (A + k) N - size A N + k / 2 * (Real.log (A + 2 * N) - Real.log A)| ≤ N * (k * (k + 2) / A ^ 2 + N * (2 * k / A ^ 3)) := by
  have A0 : 0 < A := by linarith
  induction N with
  | zero => simp [size_zero]
  | succ N ih =>
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [size_step (by linarith), size_step (by linarith), step_log (by linarith), step_log (by linarith)]
    have sums : |∑ j ∈ Finset.range (N + 1), (bit (2 * A + 2 * N + 2 * j + 2 * k) - bit (2 * A + 2 * N + 2 * j))| ≤ (N + 1) * (2 * k / A ^ 3) := by
      have one : ∀ j ∈ Finset.range (N + 1), |bit (2 * A + 2 * N + 2 * j + 2 * k) - bit (2 * A + 2 * N + 2 * j)| ≤ 2 * k / A ^ 3 := fun j _ => by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        exact bit_shift hA hk (by linarith)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have e : ∑ j ∈ Finset.range (N + 1), bit (2 * (A + k) + 2 * N + 2 * j) = ∑ j ∈ Finset.range (N + 1), (bit (2 * A + 2 * N + 2 * j + 2 * k) - bit (2 * A + 2 * N + 2 * j)) + ∑ j ∈ Finset.range (N + 1), bit (2 * A + 2 * N + 2 * j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [sub_add_cancel]; congr 1; ring
    have l := log_pair (x := A + 2 * N) A0 (by linarith) hk
    have m1 : Real.log (2 * (A + k + 2 * N)) = Real.log 2 + Real.log (A + 2 * N + k) := by rw [Real.log_mul two_ne_zero (by positivity)]; congr 2; ring
    have m2 : Real.log (2 * (A + 2 * N)) = Real.log 2 + Real.log (A + 2 * N) := Real.log_mul two_ne_zero (by positivity)
    rw [e, m1, m2]
    push_cast
    rw [show A + 2 * ((N : ℝ) + 1) = A + 2 * N + 2 by ring]
    set P := ∑ j ∈ Finset.range (N + 1), (bit (2 * A + 2 * N + 2 * j + 2 * k) - bit (2 * A + 2 * N + 2 * j))
    set X := -(Real.log (A + 2 * N + k) - Real.log (A + 2 * N)) + k / 2 * (Real.log (A + 2 * N + 2) - Real.log (A + 2 * N))
    set Y := Priced.size (A + k) N - Priced.size A N + k / 2 * (Real.log (A + 2 * N) - Real.log A)
    have t : ∀ a b c d f g h i m : ℝ, a - (b + c) + (P + d) + f - (a - (b + g) + d + h) + k / 2 * (i - m) = (-(c - g) + k / 2 * (i - g)) + P + (f - h + k / 2 * (g - m)) := fun a b c d f g h i m => by ring
    rw [t]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add l sums)) ih).trans ?_)
    have : 0 ≤ (N : ℝ) * (2 * k / A ^ 3) := by positivity
    nlinarith

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 ≤ ν)

/-- **The energy of the state.** -/
noncomputable def worth (α ν : ℝ) : ℝ := Real.log ((α + 2 * ν) / α) / 4

variable {n : ℝ → ℕ}
include α0 ν0

theorem size_limit (hn : ∀ c, n c ≤ width c) (μ : ℝ) {k : ℝ} (hk : 0 ≤ k) : Tendsto (fun c => size (c * α + μ + k) (least ν c + n c) - size (c * α + μ) (least ν c + n c)) atTop (𝓝 (-(2 * k * worth α ν))) := by
  have R0 := ratio_pos α0 ν0
  set R := ratio α ν
  have first : Tendsto (fun c : ℝ => (c * α + μ) / c) atTop (𝓝 α) := by
    have : Tendsto (fun c : ℝ => α + μ / c) atTop (𝓝 (α + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c c0
    field_simp
  have large : Tendsto (fun c : ℝ => c * α + μ) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const α0)
  have logs : Tendsto (fun c => Real.log (c * α + μ + 2 * ((least ν c + n c : ℕ) : ℝ)) - Real.log (c * α + μ)) atTop (𝓝 (Real.log ((α + 2 * ν) / α))) := by
    have a := (first.add ((count_limit ν0 hn 0).const_mul 2)).div first α0.ne'
    have b := (Real.continuousAt_log (div_pos (by positivity : 0 < α + 2 * ν) α0).ne').tendsto.comp a
    refine b.congr' ?_
    filter_upwards [large.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with c h c0
    have p : 0 < c * α + μ + 2 * ((least ν c + n c : ℕ) : ℝ) := by positivity
    rw [← Real.log_div p.ne' h.ne']
    simp only [Function.comp, add_zero, Pi.div_apply]
    congr 1
    field_simp
  have rest : Tendsto (fun c => size (c * α + μ + k) (least ν c + n c) - size (c * α + μ) (least ν c + n c) + k / 2 * (Real.log (c * α + μ + 2 * ((least ν c + n c : ℕ) : ℝ)) - Real.log (c * α + μ))) atTop (𝓝 0) := by
    have z : Tendsto (fun c : ℝ => (R * (k * (k + 2)) + R ^ 2 * (2 * k)) / (c * α + μ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
    refine squeeze_zero_norm' ?_ z
    filter_upwards [fits α0 ν0 μ 1] with c ⟨h1, h2⟩
    have A0 : 0 < c * α + μ := by linarith
    rw [Real.norm_eq_abs]
    refine (size_shift h1 hk _).trans ?_
    have m := h2 (n c) (hn c)
    set N : ℝ := ((least ν c + n c : ℕ) : ℝ)
    set A := c * α + μ
    have N0 : 0 ≤ N := Nat.cast_nonneg _
    calc N * (k * (k + 2) / A ^ 2 + N * (2 * k / A ^ 3)) ≤ R * A * (k * (k + 2) / A ^ 2 + R * A * (2 * k / A ^ 3)) :=
          mul_le_mul m (add_le_add le_rfl (mul_le_mul_of_nonneg_right m (by positivity))) (by positivity) (by positivity)
      _ = _ := by field_simp
  have := rest.sub (logs.const_mul (k / 2))
  rw [show 0 - k / 2 * Real.log ((α + 2 * ν) / α) = -(2 * k * worth α ν) by rw [worth]; ring] at this
  exact this.congr fun c => by ring

/-- **The length of each row after a damping.** -/
theorem term_limit (hn : ∀ c, n c ≤ width c) (κ : ℝ) : Tendsto (fun c => ‖term α ν c κ (n c)‖ ^ 2) atTop (𝓝 (Real.exp (-(2 * κ * worth α ν)))) := by
  have logs : Tendsto (fun c => size (c * α + κ) (least ν c + n c) - size (c * α) (least ν c + n c)) atTop (𝓝 (-(2 * κ * worth α ν))) := by
    rcases le_total 0 κ with k | k
    · simpa only [add_zero] using size_limit α0 ν0 hn 0 k
    · have := (size_limit α0 ν0 hn κ (neg_nonneg.mpr k)).neg
      rw [show - -(2 * -κ * worth α ν) = -(2 * κ * worth α ν) by ring] at this
      exact this.congr fun c => by rw [add_neg_cancel_right]; ring
  refine ((Real.continuous_exp.tendsto _).comp logs).congr' ?_
  filter_upwards [fits α0 ν0 κ 1, fits α0 ν0 0 1] with c ⟨h1, _⟩ ⟨h3, _⟩
  rw [add_zero] at h3
  have p0 := row_pos (A := c * α) (by linarith) (least ν c + n c)
  have p1 := row_pos (A := c * α + κ) (by linarith) (least ν c + n c)
  simp only [Function.comp, size]
  rw [term_norm, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity), mul_pow, inv_pow, div_eq_inv_mul]

/-- **The length of the state after a damping.** -/
theorem turned_length (κ : ℝ) : Tendsto (fun c => ‖turned α ν c κ‖ ^ 2 / width c) atTop (𝓝 (Real.exp (-(2 * κ * worth α ν)))) := by
  set l := Real.exp (-(2 * κ * worth α ν))
  refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
  have s := select (F := fun c j => ((‖term α ν c κ j‖ ^ 2 : ℝ) : ℂ)) (x := (l : ℂ)) (fun n hn => (Complex.continuous_ofReal.tendsto _).comp (term_limit α0 ν0 hn κ)) (half_pos ε0)
  filter_upwards [s, width_large.eventually (eventually_gt_atTop 0)] with c hc w0
  have e := sum_exact (v := fun j => term α ν c κ (j + 1)) (M := least ν c + 1) (fun j => by
    have := term_band (α := α) (ν := ν) c κ (j + 1)
    push_cast at this ⊢
    rwa [show ((least ν c : ℤ) + 1 + j) = least ν c + (j + 1) by ring]) (width c)
  have d : ‖turned α ν c κ‖ ^ 2 / width c - l = (∑ j ∈ Finset.range (width c), (‖term α ν c κ (j + 1)‖ ^ 2 - l)) / width c := by
    rw [Turns.turned, e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [Real.dist_eq, d, abs_div, abs_of_pos w0, div_lt_iff₀ w0]
  have b : ∀ j ∈ Finset.range (width c), |‖term α ν c κ (j + 1)‖ ^ 2 - l| ≤ ε / 2 := fun j hj => by
    have := hc (j + 1) (by have := Finset.mem_range.mp hj; omega)
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum b).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith
end state

section damping
variable {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ}

/-- **The energy of a state with a definite geometry is sharp if the length after a damping has a limit.** To damp the state is then the same as to multiply it by a number, up to a rest that gets small. -/
theorem damp (H : Firm.Solid S μ) {E : ℝ} (R : ∀ κ k : ℝ, 0 ≤ k → Tendsto (fun c => ‖S c (κ + k)‖ ^ 2 / ‖S c κ‖ ^ 2) atTop (𝓝 (Real.exp (-(2 * k * E))))) (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (fun c => S c (κ + k) - (Real.exp (-(k * E)) : ℂ) • S c κ) =o[atTop] Firm.size S := by
  have k2 : 0 ≤ k / 2 := by linarith
  let N : ℝ → ℝ → ℝ := fun c κ => ‖S c κ‖ ^ 2
  have pos : ∀ᶠ c in atTop, 0 < N c κ := by
    obtain ⟨C, hC⟩ := (H.lasts κ).bound
    filter_upwards [hC, H.there] with c h1 h2
    refine pow_pos (lt_of_le_of_ne (norm_nonneg _) fun z => ?_) 2
    rw [← z, mul_zero, Real.norm_eq_abs, abs_of_pos h2] at h1
    linarith
  let l := Real.exp (-(k * E))
  have l2 : Real.exp (-(2 * k * E)) = l ^ 2 := by simp only [l]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have l1 : Real.exp (-(2 * (k / 2) * E)) = l := by simp only [l]; congr 1; ring
  have t : Tendsto (fun c => N c (κ + k) / N c κ - 2 * l * (N c (κ + k / 2) / N c κ) + l ^ 2) atTop (𝓝 0) := by
    have := (((R κ k hk).sub ((R κ (k / 2) k2).const_mul (2 * l))).add_const (l ^ 2))
    rw [l2, l1, show l ^ 2 - 2 * l * l + l ^ 2 = 0 by ring] at this
    exact this
  have sq : ∀ᶠ c in atTop, ‖S c (κ + k) - (l : ℂ) • S c κ‖ ^ 2 = (N c (κ + k) / N c κ - 2 * l * (N c (κ + k / 2) / N c κ) + l ^ 2) * N c κ := by
    filter_upwards [H.slid κ k2, H.slid (κ + k / 2) k2, pos] with c h1 h2 p
    have b1 : (ahead (k / 2) k2).bar = ahead (k / 2) k2 := ahead_bar _
    rw [show κ + k / 2 + k / 2 = κ + k by ring] at h2
    have i : ⟪S c (κ + k), (l : ℂ) • S c κ⟫_ℂ = ((l * N c (κ + k / 2) : ℝ) : ℂ) := by
      rw [inner_smul_right, ← h2, slide_inner, b1, h1, inner_self_eq_norm_sq_to_K]
      simp [N]
    have := @norm_sub_sq ℂ _ _ _ _ (S c (κ + k)) ((l : ℂ) • S c κ)
    rw [this, i, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have p := p.ne'
    show N c (κ + k) - 2 * Complex.re ((l * N c (κ + k / 2) : ℝ) : ℂ) + l ^ 2 * N c κ = _
    rw [Complex.ofReal_re]
    field_simp
  have bounded : (fun c => S c κ) =O[atTop] Firm.size S := H.tame κ [] (by simp)
  have o : (fun c => ‖S c (κ + k) - (l : ℂ) • S c κ‖ ^ 2) =o[atTop] fun c => Firm.size S c ^ 2 := by
    refine (((isLittleO_one_iff ℝ).mpr t).mul_isBigO (bounded.norm_left.pow 2)).congr' ?_ (Eventually.of_forall fun c => one_mul _)
    filter_upwards [sq] with c hc
    exact hc.symm
  exact IsLittleO.of_norm_left (o.of_pow two_ne_zero)
end damping

section energy
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)
include α0 ν0

/-- **The energy of the state with both polarizations is sharp.** -/
theorem turned_energy (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) : (fun c => turned α ν c (κ + k) - (Real.exp (-(k * worth α ν)) : ℂ) • turned α ν c κ) =o[atTop] Firm.size (turned α ν) := by
  refine damp (turned_solid α0 ν0) (fun κ k _ => ?_) κ hk
  have := (turned_length α0 ν0.le (κ + k)).div (turned_length α0 ν0.le κ) (Real.exp_pos _).ne'
  rw [← Real.exp_sub, show -(2 * (κ + k) * worth α ν) - -(2 * κ * worth α ν) = -(2 * k * worth α ν) by ring] at this
  refine this.congr' ?_
  filter_upwards [width_large.eventually (eventually_gt_atTop 0)] with c w0
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ w0.ne']

/-- The energy is positive, and it takes every positive value. -/
theorem worth_pos : 0 < worth α ν := by
  rw [worth]
  refine div_pos (Real.log_pos ?_) (by norm_num)
  rw [lt_div_iff₀ α0]
  linarith

omit ν0 in
theorem worth_all {E : ℝ} (E0 : 0 < E) : ∃ ν : ℝ, 0 < ν ∧ worth α ν = E := by
  have h : 1 < Real.exp (4 * E) := Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨α * (Real.exp (4 * E) - 1) / 2, by have := mul_pos α0 (sub_pos.mpr h); linarith, ?_⟩
  rw [worth, show (α + 2 * (α * (Real.exp (4 * E) - 1) / 2)) / α = Real.exp (4 * E) by field_simp; ring, Real.log_exp]
  ring
end energy

#print axioms pair_log
#print axioms step_log
#print axioms bit_shift
#print axioms log_near
#print axioms log_pair
#print axioms size_step
#print axioms size_zero
#print axioms size_shift
#print axioms size_limit
#print axioms term_limit
#print axioms turned_length
#print axioms damp
#print axioms turned_energy
#print axioms worth_pos
#print axioms worth_all
end Priced
