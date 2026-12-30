import Rings

/- **The rings are stable, with a constant that does not depend on their number.** Take two motions of the waves on the rings, with the same clocks. The energy norm of their distance grows at most at a fixed rate. The rate depends on the size of the space, on the energy of the clocks, on the least distance of a clock from the axis, and on how smooth one of the two motions is. It does not depend on the number of rings. This holds for large differences too. -/
namespace Sturdy
open Finset Rings

/-- The sizes in the problem: `(n + 1) d` is at most `R`, the clocks on a ring have at most the energy `E d`, and there are none nearer to the axis than `ρ`. -/
structure Laid (R ρ E d : ℝ) (n : ℕ) (m : ℕ → ℝ) : Prop where
  thin : 0 < d
  size : (n + 1) * d ≤ R
  apart : 0 < ρ
  bound : 0 ≤ E
  light : ∀ i, 0 ≤ m i
  heavy : ∀ i, m i ≤ E * d
  far : ∀ i, m i ≠ 0 → ρ ≤ (i + 1 / 2) * d

variable {R ρ E d : ℝ} {n : ℕ} {m : ℕ → ℝ}

theorem Laid.wide (h : Laid R ρ E d n m) : 0 < R := lt_of_lt_of_le (mul_pos (by positivity) h.thin) h.size

theorem Laid.near (h : Laid R ρ E d n m) {j : ℕ} (hj : j ≤ n + 1) : j * d ≤ R := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.thin.le).trans h.size

/-- The energy norm of a difference. -/
noncomputable def norm2 (d : ℝ) (n : ℕ) (x y : ℕ → ℝ) : ℝ := ∑ j ∈ range n, ((j + 1) * (x (j + 1) - x j) ^ 2 + wt d j * x j ^ 2 + wt d j * y j ^ 2)

theorem root_sum {f g : ℕ → ℝ} {S T : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (hf : ∑ j ∈ range n, f j ^ 2 ≤ S ^ 2) (hg : ∑ j ∈ range n, g j ^ 2 ≤ T ^ 2) : ∑ j ∈ range n, |f j| * |g j| ≤ S * T := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg S0 T0) |>.2
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  rw [mul_pow]
  exact mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

section parts
variable (h : Laid R ρ E d n m) {x y : ℕ → ℝ} {S : ℝ} (S0 : 0 ≤ S) (hS : norm2 d n x y ≤ S ^ 2)
include h S0 hS

omit S0 in
theorem link_sq : ∑ j ∈ range n, ((j : ℝ) + 1) * (x (j + 1) - x j) ^ 2 ≤ S ^ 2 := (sum_le_sum fun j _ => by
  have := wt_pos h.thin j
  have a : 0 ≤ wt d j * x j ^ 2 := by positivity
  have b : 0 ≤ wt d j * y j ^ 2 := by positivity
  linarith).trans hS

omit S0 in
theorem high_sq : ∑ j ∈ range n, wt d j * x j ^ 2 ≤ S ^ 2 := (sum_le_sum fun j _ => by
  have := wt_pos h.thin j
  have a : 0 ≤ ((j : ℝ) + 1) * (x (j + 1) - x j) ^ 2 := by positivity
  have b : 0 ≤ wt d j * y j ^ 2 := by positivity
  linarith).trans hS

omit S0 in
theorem fast_sq : ∑ j ∈ range n, wt d j * y j ^ 2 ≤ S ^ 2 := (sum_le_sum fun j _ => by
  have := wt_pos h.thin j
  have a : 0 ≤ ((j : ℝ) + 1) * (x (j + 1) - x j) ^ 2 := by positivity
  have b : 0 ≤ wt d j * x j ^ 2 := by positivity
  linarith).trans hS

omit S0 hS in
theorem weights : ∑ j ∈ range n, wt d j ≤ R ^ 2 ∧ ∑ j ∈ range n, ((j : ℝ) + 1) * d ^ 2 ≤ R ^ 2 := by
  have d0 := h.thin
  have b : ∑ j ∈ range n, ((j : ℝ) + 1) * d ^ 2 ≤ R ^ 2 := by
    calc ∑ j ∈ range n, ((j : ℝ) + 1) * d ^ 2 ≤ ∑ j ∈ range n, ((n : ℝ) + 1) * d ^ 2 := sum_le_sum fun j hj => by
          have jn : (j : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = n * (((n : ℝ) + 1) * d ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * d ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (((n : ℝ) + 1) * d) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h.size 2
  exact ⟨(sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans b, b⟩

omit hS in
theorem weighed (z : ℕ → ℝ) (hz : ∑ j ∈ range n, wt d j * z j ^ 2 ≤ S ^ 2) : ∑ j ∈ range n, wt d j * |z j| ≤ S * R := by
  have q : ∀ j, √(wt d j) ^ 2 = wt d j := fun j => Real.sq_sqrt (wt_pos h.thin j).le
  have := root_sum (n := n) (f := fun j => √(wt d j) * z j) (g := fun j => √(wt d j)) S0 h.wide.le (by simpa only [mul_pow, q] using hz) (by simpa only [q] using (weights h).1)
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  linear_combination (-|z j|) * q j

theorem linked : ∑ j ∈ range n, ((j : ℝ) + 1) * d * |x (j + 1) - x j| ≤ S * R := by
  have q : ∀ j : ℕ, √((j : ℝ) + 1) ^ 2 = j + 1 := fun j => Real.sq_sqrt (by positivity)
  have := root_sum (n := n) (f := fun j => √((j : ℝ) + 1) * (x (j + 1) - x j)) (g := fun j => √((j : ℝ) + 1) * d) S0 h.wide.le (by simpa only [mul_pow, q] using link_sq h hS) (by simpa only [mul_pow, q] using (weights h).2)
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos h.thin]
  linear_combination (-(d * |x (j + 1) - x j|)) * q j

omit S0 hS in
/-- The sum of the inverse distances outside of a clock. -/
theorem inverse {i : ℕ} (hi : ρ ≤ (i + 1 / 2) * d) : ∑ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹ ≤ R / ρ := by
  have d0 := h.thin
  have r0 := h.apart
  have one : ∀ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹ ≤ d / ρ := fun j hj => by
    have : (i : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) r0, one_mul]
    nlinarith
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right ?_ d0.le).trans h.size) r0.le
  exact_mod_cast (Nat.sub_le n i).trans (Nat.le_succ n)

/-- Away from the axis the height itself is small if the energy norm is small. -/
theorem height (xn : x n = 0) {i : ℕ} (hn : i ≤ n) (hi : ρ ≤ (i + 1 / 2) * d) : |x i| ≤ (1 + R / ρ) * S := by
  have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
  have e : x i = -∑ j ∈ Ico i n, (x (j + 1) - x j) := by rw [sum_Ico_sub x hn, xn]; ring
  have a : |x i| ≤ ∑ j ∈ Ico i n, |x (j + 1) - x j| := by rw [e, abs_neg]; exact abs_sum_le_sum_abs _ _
  refine a.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have q : ∀ j : ℕ, √((j : ℝ) + 1) ^ 2 = j + 1 := fun j => Real.sq_sqrt (by positivity)
  have q0 : ∀ j : ℕ, 0 < √((j : ℝ) + 1) := fun j => Real.sqrt_pos.mpr (by positivity)
  have c := sum_mul_sq_le_sq_mul_sq (Ico i n) (fun j : ℕ => (√((j : ℝ) + 1))⁻¹) fun j => √((j : ℝ) + 1) * |x (j + 1) - x j|
  have c1 : ∀ j : ℕ, (√((j : ℝ) + 1))⁻¹ * (√((j : ℝ) + 1) * |x (j + 1) - x j|) = |x (j + 1) - x j| := fun j => inv_mul_cancel_left₀ (q0 j).ne' _
  simp only [c1, inv_pow, mul_pow, q, sq_abs] at c
  refine c.trans ?_
  have l : ∑ j ∈ Ico i n, ((j : ℝ) + 1) * (x (j + 1) - x j) ^ 2 ≤ S ^ 2 := (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun _ _ _ => by positivity).trans (link_sq h hS)
  refine (mul_le_mul (inverse h hi) l (sum_nonneg fun _ _ => by positivity) J0).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
end parts

theorem expo {X Y J : ℝ} (hX : X ≤ J) (hY : Y ≤ J) : |Real.exp X - Real.exp Y| ≤ Real.exp J * min 1 |X - Y| := by
  wlog l : Y ≤ X generalizing X Y
  · rw [abs_sub_comm, abs_sub_comm X]
    exact this hY hX (le_of_not_ge l)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr l)), abs_of_nonneg (sub_nonneg.mpr l)]
  have e : Real.exp X - Real.exp Y = Real.exp X * (1 - Real.exp (-(X - Y))) := by rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  rw [e]
  have p := Real.exp_pos (-(X - Y))
  have q := Real.add_one_le_exp (-(X - Y))
  refine mul_le_mul (Real.exp_le_exp.mpr hX) (le_min (by linarith) (by linarith)) ?_ (Real.exp_pos _).le
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem cap {S c t : ℝ} (S0 : 0 ≤ S) (c0 : 0 ≤ c) (ht : t ≤ S ^ 2 + c * S) : min 1 t ≤ (1 + c) * S := by
  rcases le_total S 1 with s | s
  · refine (min_le_right _ _).trans (ht.trans ?_)
    nlinarith
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg c0 S0]

/-- What the estimates need from the smooth motion: `M` bounds it and its changes from ring to ring. -/
structure Even (M d : ℝ) (n : ℕ) (ψ₀ p₀ : ℕ → ℝ) : Prop where
  good : 0 ≤ M
  edge : ψ₀ n = 0
  still : p₀ n = 0
  tilt : ∀ j, j < n → |ψ₀ (j + 1) - ψ₀ j| ≤ M * d
  curved : ∀ j, j < n → |((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))| ≤ M * wt d j
  fast : ∀ j, j ≤ n → |p₀ j| ≤ M
  slope : ∀ j, j < n → |p₀ (j + 1) - p₀ j| ≤ M * d

/-- The constant for the rates of the clocks. -/
noncomputable def rateC (R ρ M : ℝ) : ℝ := Real.exp (R / ρ) * (1 + (4 * M * R + (1 + R / ρ)))

/-- The constant for the speed of light. -/
noncomputable def lightC (R ρ E M : ℝ) : ℝ := (1 + 4 * M * R) + R * E * rateC R ρ M

section compare
variable (h : Laid R ρ E d n m) {M : ℝ} {ψ₀ p₀ ψ p : ℕ → ℝ} (e : Even M d n ψ₀ p₀) (ψn : ψ n = 0) {S : ℝ} (S0 : 0 ≤ S) (hS : norm2 d n (fun j => ψ j - ψ₀ j) (fun j => p j - p₀ j) ≤ S ^ 2)
include h e S0 hS

theorem above_near (i : ℕ) : |above d n ψ p i - above d n ψ₀ p₀ i| ≤ S ^ 2 + 4 * M * R * S := by
  have d0 := h.thin
  rw [above, above, ← sum_sub_distrib]
  have one : ∀ j ∈ range n, |swing d ψ p j - swing d ψ₀ p₀ j| ≤ (((j : ℝ) + 1) * ((ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)) ^ 2 + wt d j * (p j - p₀ j) ^ 2) + (2 * M * (((j : ℝ) + 1) * d * |(ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)|) + 2 * M * (wt d j * |p j - p₀ j|)) := fun j hj => by
    have jn := mem_range.mp hj
    have w := wt_pos d0 j
    set u := (ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j) with hu
    set y := p j - p₀ j with hy
    have s : swing d ψ p j - swing d ψ₀ p₀ j = ((j : ℝ) + 1) * u ^ 2 + wt d j * y ^ 2 + (((j : ℝ) + 1) * (2 * (ψ₀ (j + 1) - ψ₀ j) * u) + wt d j * (2 * p₀ j * y)) := by
      rw [swing, swing, hu, hy]; ring
    have a1 : |((j : ℝ) + 1) * (2 * (ψ₀ (j + 1) - ψ₀ j) * u)| ≤ 2 * M * (((j : ℝ) + 1) * d * |u|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < j + 1)]
      have := mul_le_mul_of_nonneg_right (e.tilt j jn) (abs_nonneg u)
      calc ((j : ℝ) + 1) * (2 * |ψ₀ (j + 1) - ψ₀ j| * |u|) = 2 * ((j : ℝ) + 1) * (|ψ₀ (j + 1) - ψ₀ j| * |u|) := by ring
        _ ≤ 2 * ((j : ℝ) + 1) * (M * d * |u|) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have a2 : |wt d j * (2 * p₀ j * y)| ≤ 2 * M * (wt d j * |y|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos w]
      have := mul_le_mul_of_nonneg_right (e.fast j jn.le) (abs_nonneg y)
      calc wt d j * (2 * |p₀ j| * |y|) = 2 * wt d j * (|p₀ j| * |y|) := by ring
        _ ≤ 2 * wt d j * (M * |y|) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    rw [s]
    refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (by positivity)).le ((abs_add_le _ _).trans (add_le_add a1 a2)))
  have sub : ∑ j ∈ Ico i n, |swing d ψ p j - swing d ψ₀ p₀ j| ≤ ∑ j ∈ range n, |swing d ψ p j - swing d ψ₀ p₀ j| := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun _ _ _ => abs_nonneg _
  refine (abs_sum_le_sum_abs _ _).trans (sub.trans ((sum_le_sum one).trans ?_))
  rw [sum_add_distrib, sum_add_distrib (f := fun j : ℕ => 2 * M * (((j : ℝ) + 1) * d * |(ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)|)), ← mul_sum, ← mul_sum]
  have b1 : ∑ j ∈ range n, (((j : ℝ) + 1) * ((ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)) ^ 2 + wt d j * (p j - p₀ j) ^ 2) ≤ S ^ 2 := (sum_le_sum fun j _ => by
    have := wt_pos d0 j
    have : 0 ≤ wt d j * (ψ j - ψ₀ j) ^ 2 := by positivity
    linarith).trans hS
  have b2 := linked h S0 hS
  have b3 := weighed h S0 (fun j => p j - p₀ j) (fast_sq h hS)
  have M2 : 0 ≤ 2 * M := by linarith [e.good]
  have := mul_le_mul_of_nonneg_left b2 M2
  have := mul_le_mul_of_nonneg_left b3 M2
  linarith

omit e S0 hS in
/-- The rate of a clock away from the axis has a bound that does not depend on the waves. -/
theorem slow_le (ψn : ψ n = 0) {i : ℕ} (hn : i ≤ n) (hi : ρ ≤ (i + 1 / 2) * d) : -above d n ψ p i - ψ i ≤ R / ρ := by
  have D := deep h.thin ψn hn (p := p) one_pos
  have J := inverse h hi
  have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
  have : (∑ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹) / (4 * 1) ≤ R / ρ := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith

include ψn in
/-- **The rates of the clocks are near to each other if the waves are.** -/
theorem slow_near {i : ℕ} (hn : i ≤ n) (hi : ρ ≤ (i + 1 / 2) * d) : |slow d n ψ p i - slow d n ψ₀ p₀ i| ≤ rateC R ρ M * S := by
  have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
  have M0 := e.good
  have R0 := h.wide
  refine (expo (slow_le h ψn hn hi) (slow_le h e.edge hn hi)).trans ?_
  rw [rateC, mul_assoc]
  refine mul_le_mul_of_nonneg_left (cap S0 (by positivity) ?_) (Real.exp_pos _).le
  have a := above_near h e S0 hS i
  have b := height h S0 hS (by simp only [ψn, e.edge, sub_zero]) hn hi
  have s : -above d n ψ p i - ψ i - (-above d n ψ₀ p₀ i - ψ₀ i) = -(above d n ψ p i - above d n ψ₀ p₀ i) - (ψ i - ψ₀ i) := by ring
  rw [s]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

include ψn in
theorem load_near {i : ℕ} (hn : i ≤ n) : m i * |slow d n ψ p i - slow d n ψ₀ p₀ i| ≤ E * d * (rateC R ρ M * S) := by
  have d0 := h.thin
  by_cases c : m i = 0
  · have M0 := e.good
    have R0 := h.wide
    have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
    have E0 := h.bound
    rw [c, zero_mul, rateC]
    positivity
  · exact mul_le_mul (h.heavy i) (slow_near h e ψn S0 hS hn (h.far i c)) (abs_nonneg _) (mul_nonneg h.bound d0.le)

include ψn in
/-- The same for the speed of light. -/
theorem speed_near {j : ℕ} (hj : j ≤ n + 1) : |speed d n m ψ p j - speed d n m ψ₀ p₀ j| ≤ lightC R ρ E M * S := by
  have d0 := h.thin
  have M0 := e.good
  have R0 := h.wide
  have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
  have E0 := h.bound
  have c0 : 0 ≤ rateC R ρ M := by rw [rateC]; positivity
  have a : |Real.exp (-above d n ψ p 0) - Real.exp (-above d n ψ₀ p₀ 0)| ≤ (1 + 4 * M * R) * S := by
    refine (expo (J := 0) (neg_nonpos.mpr (above_pos d0 _ _ _)) (neg_nonpos.mpr (above_pos d0 _ _ _))).trans ?_
    rw [Real.exp_zero, one_mul]
    refine cap S0 (by positivity) ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact above_near h e S0 hS 0
  have b : |∑ i ∈ range j, m i * (slow d n ψ p i - slow d n ψ₀ p₀ i)| ≤ R * E * rateC R ρ M * S := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => E * d * (rateC R ρ M * S)) fun i hi => ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (h.light i)]
      exact load_near h e ψn S0 hS (Nat.lt_succ_iff.mp ((mem_range.mp hi).trans_le hj))
    · rw [sum_const, card_range, nsmul_eq_mul]
      calc (j : ℝ) * (E * d * (rateC R ρ M * S)) = (j * d) * (E * (rateC R ρ M * S)) := by ring
        _ ≤ R * (E * (rateC R ρ M * S)) := mul_le_mul_of_nonneg_right (h.near hj) (by positivity)
        _ = _ := by ring
  have s : speed d n m ψ p j - speed d n m ψ₀ p₀ j = (Real.exp (-above d n ψ p 0) - Real.exp (-above d n ψ₀ p₀ 0)) - ∑ i ∈ range j, m i * (slow d n ψ p i - slow d n ψ₀ p₀ i) := by
    simp only [speed, mul_sub, sum_sub_distrib]; ring
  rw [s]
  refine (abs_sub _ _).trans ((add_le_add a b).trans_eq ?_)
  rw [lightC]
  ring

omit e S0 hS in
theorem load_le (ψn : ψ n = 0) {i : ℕ} (hn : i ≤ n) : m i * slow d n ψ p i ≤ E * d * Real.exp (R / ρ) := by
  have d0 := h.thin
  by_cases c : m i = 0
  · have E0 := h.bound
    rw [c, zero_mul]
    positivity
  · exact mul_le_mul (h.heavy i) (Real.exp_le_exp.mpr (slow_le h ψn hn (h.far i c))) (Real.exp_pos _).le (mul_nonneg h.bound d0.le)

omit e S0 hS in
theorem speed_le (ψn : ψ n = 0) {j : ℕ} (hj : j ≤ n + 1) : |speed d n m ψ p j| ≤ 1 + R * E * Real.exp (R / ρ) := by
  have d0 := h.thin
  have E0 := h.bound
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (above_pos d0 _ _ _))
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => E * d * Real.exp (R / ρ)) fun i hi => ?_).trans ?_)
    · rw [abs_of_nonneg (mul_nonneg (h.light i) (slow_pos _ _ _).le)]
      exact load_le h ψn (Nat.lt_succ_iff.mp ((mem_range.mp hi).trans_le hj))
    · rw [sum_const, card_range, nsmul_eq_mul]
      calc (j : ℝ) * (E * d * Real.exp (R / ρ)) = (j * d) * (E * Real.exp (R / ρ)) := by ring
        _ ≤ R * (E * Real.exp (R / ρ)) := mul_le_mul_of_nonneg_right (h.near hj) (by positivity)
        _ = _ := by ring
end compare

theorem mul_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a * b ≤ A * B := (le_abs_self _).trans ((abs_mul a b).le.trans (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)))

/-- The rate at which two motions can go apart. It does not contain the number of rings. -/
noncomputable def apartC (R ρ E M : ℝ) : ℝ :=
  E * Real.exp (R / ρ) + 3 * ((lightC R ρ E M * M + M * (E * rateC R ρ M)) * R) + (1 + R * E * Real.exp (R / ρ)) + E / ρ * rateC R ρ M * R + 3 / 2

section main
variable (h : Laid R ρ E d n m) {M : ℝ} {ψ₀ p₀ ψ p : ℕ → ℝ} (e : Even M d n ψ₀ p₀) (ψn : ψ n = 0) (pn : p n = 0)
include h e ψn pn

set_option maxHeartbeats 1000000 in
/-- **Two motions of the waves with the same clocks go apart at most at a fixed rate.** The first motion obeys the law of the rings exactly. The second one is smooth and has the velocities `v₀` and `u₀`; it obeys the law up to `θ`. -/
theorem sturdy {v₀ u₀ : ℕ → ℝ} {θ : ℝ} (θ0 : 0 ≤ θ) (r1 : ∀ j, j < n → |v₀ j - rise d n m ψ₀ p₀ j| ≤ θ) (r2 : ∀ j, j < n → |(v₀ (j + 1) - rise d n m ψ₀ p₀ (j + 1)) - (v₀ j - rise d n m ψ₀ p₀ j)| ≤ θ * d)
    (r3 : ∀ j, j < n → |wt d j * u₀ j - push d n m ψ₀ p₀ j| ≤ θ * d) :
    ∑ j ∈ range n, (((j : ℝ) + 1) * ((ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)) * ((rise d n m ψ p (j + 1) - v₀ (j + 1)) - (rise d n m ψ p j - v₀ j)) + wt d j * (ψ j - ψ₀ j) * (rise d n m ψ p j - v₀ j) + (p j - p₀ j) * (push d n m ψ p j - wt d j * u₀ j))
      ≤ apartC R ρ E M * norm2 d n (fun j => ψ j - ψ₀ j) (fun j => p j - p₀ j) + θ ^ 2 * (n + R ^ 2) := by
  have d0 := h.thin
  have M0 := e.good
  have R0 := h.wide
  have J0 : 0 ≤ R / ρ := div_nonneg h.wide.le h.apart.le
  have E0 := h.bound
  have r0 := h.apart
  set V := norm2 d n (fun j => ψ j - ψ₀ j) (fun j => p j - p₀ j) with hV
  have V0 : 0 ≤ V := sum_nonneg fun j _ => by have := wt_pos d0 j; positivity
  set S := √V
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have SS : S ^ 2 = V := Real.sq_sqrt V0
  have hS : norm2 d n (fun j => ψ j - ψ₀ j) (fun j => p j - p₀ j) ≤ S ^ 2 := SS.ge
  set K := Real.exp (R / ρ)
  have K0 : 0 < K := Real.exp_pos _
  set c₂ := rateC R ρ M with hc₂
  have c₂0 : 0 ≤ c₂ := by rw [hc₂, rateC]; positivity
  set c₁ := lightC R ρ E M with hc₁
  have c₁0 : 0 ≤ c₁ := by rw [hc₁, lightC]; positivity
  let x : ℕ → ℝ := fun j => ψ j - ψ₀ j
  let y : ℕ → ℝ := fun j => p j - p₀ j
  let κ : ℕ → ℝ := fun j => speed d n m ψ p j - speed d n m ψ₀ p₀ j
  let σ : ℕ → ℝ := fun j => slow d n ψ p j - slow d n ψ₀ p₀ j
  let g : ℕ → ℝ := fun j => j * speed d n m ψ p j * (x j - x (j - 1))
  have yn : y n = 0 := by simp only [y, pn, e.still, sub_zero]
  -- the bounds from the comparison
  have hκ : ∀ j, j ≤ n + 1 → |κ j| ≤ c₁ * S := fun j hj => speed_near h e ψn S0 hS hj
  have hσ : ∀ j, j ≤ n → |m j * σ j| ≤ E * d * (c₂ * S) := fun j hj => by
    rw [abs_mul, abs_of_nonneg (h.light j)]
    exact load_near h e ψn S0 hS hj
  have hσ' : ∀ j, j ≤ n → |m j * σ j| ≤ E / ρ * (c₂ * S) * wt d j := fun j hj => by
    have w := wt_pos d0 j
    by_cases c : m j = 0
    · rw [c, zero_mul, abs_zero]; positivity
    · refine (hσ j hj).trans ?_
      have f := h.far j c
      have : E * d ≤ E / ρ * wt d j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ r0, wt]
        have := mul_le_mul_of_nonneg_left f (mul_nonneg E0 d0.le)
        linarith
      calc E * d * (c₂ * S) ≤ E / ρ * wt d j * (c₂ * S) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
  have step : ∀ j, speed d n m ψ p (j + 1) = speed d n m ψ p j - m j * slow d n ψ p j := fun j => by simp only [speed, sum_range_succ]; ring
  have step₀ : ∀ j, speed d n m ψ₀ p₀ (j + 1) = speed d n m ψ₀ p₀ j - m j * slow d n ψ₀ p₀ j := fun j => by simp only [speed, sum_range_succ]; ring
  have κs : ∀ j, κ (j + 1) = κ j - m j * σ j := fun j => by simp only [κ, σ, step, step₀]; ring
  -- each term is a part that adds up to zero, and a small rest
  have tele : ∑ j ∈ range n, (g (j + 1) * (y (j + 1) - y j) + (g (j + 1) - g j) * y j) = 0 := by
    rw [sum_add_distrib, by_parts g y (by simp [g]) n, yn, mul_zero]
    ring
  let rest : ℕ → ℝ := fun j => (((j : ℝ) + 1) * (x (j + 1) - x j)) * (-(m (j + 1) * slow d n ψ p (j + 1)) * y (j + 1))
    + (((j : ℝ) + 1) * (x (j + 1) - x j)) * (κ (j + 1 + 1) * (p₀ (j + 1) - p₀ j) + p₀ j * -(m (j + 1) * σ (j + 1)) - ((v₀ (j + 1) - rise d n m ψ₀ p₀ (j + 1)) - (v₀ j - rise d n m ψ₀ p₀ j)))
    + wt d j * x j * (speed d n m ψ p (j + 1) * y j)
    + wt d j * x j * (κ (j + 1) * p₀ j - (v₀ j - rise d n m ψ₀ p₀ j))
    + y j * (κ (j + 1) * (((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))) + j * (ψ₀ j - ψ₀ (j - 1)) * -(m j * σ j) + m j * σ j / 2)
    + y j * -(wt d j * u₀ j - push d n m ψ₀ p₀ j)
  have split : ∀ j : ℕ, ((j : ℝ) + 1) * ((ψ (j + 1) - ψ₀ (j + 1)) - (ψ j - ψ₀ j)) * ((rise d n m ψ p (j + 1) - v₀ (j + 1)) - (rise d n m ψ p j - v₀ j)) + wt d j * (ψ j - ψ₀ j) * (rise d n m ψ p j - v₀ j) + (p j - p₀ j) * (push d n m ψ p j - wt d j * u₀ j)
      = (g (j + 1) * (y (j + 1) - y j) + (g (j + 1) - g j) * y j) + rest j := fun j => by
    have a := κs (j + 1)
    have b := κs j
    have a1 := step (j + 1)
    have a2 := step₀ (j + 1)
    simp only [rest, g, push, flux, rise, Nat.add_sub_cancel, a, b, a1, a2]
    simp only [x, y, κ, σ]
    push_cast
    rw [step j, step₀ j]
    ring
  rw [sum_congr rfl fun j _ => split j, sum_add_distrib, tele, zero_add]
  -- the bound for each rest
  let A₁ := (c₁ * M + M * (E * c₂)) * S + θ
  let A₂ := c₁ * M * S + θ
  let A₃ := (c₁ * M + M * (E * c₂)) * S + E / ρ * (c₂ * S)
  have M' : ∀ j, j < n → |(j : ℝ) * (ψ₀ j - ψ₀ (j - 1))| ≤ j * (M * d) := fun j jn => by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
    cases j with
    | zero => simp only [Nat.zero_sub, sub_self, abs_zero]; positivity
    | succ j => exact e.tilt j (Nat.lt_of_succ_lt jn)
  have one : ∀ j ∈ range n, rest j ≤ E * K * (((j : ℝ) + 1) * (x (j + 1) - x j) ^ 2 / 2 + wt d (j + 1) * y (j + 1) ^ 2 / 2) + A₁ * (((j : ℝ) + 1) * d * |x (j + 1) - x j|) + (1 + R * E * K) * (wt d j * x j ^ 2 / 2 + wt d j * y j ^ 2 / 2) + A₂ * (wt d j * |x j|) + A₃ * (wt d j * |y j|) + (wt d j * y j ^ 2 / 2 + θ ^ 2) := fun j hj => by
    have jn := mem_range.mp hj
    have w := wt_pos d0 j
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have j1 : (0 : ℝ) < j + 1 := by positivity
    have l1 : |((j : ℝ) + 1) * (x (j + 1) - x j)| ≤ ((j : ℝ) + 1) * |x (j + 1) - x j| := by rw [abs_mul, abs_of_pos j1]
    have l2 : |wt d j * x j| ≤ wt d j * |x j| := by rw [abs_mul, abs_of_pos w]
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
    · have b : |-(m (j + 1) * slow d n ψ p (j + 1)) * y (j + 1)| ≤ E * d * K * |y (j + 1)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (h.light _) (slow_pos _ _ _).le)]
        exact mul_le_mul_of_nonneg_right (load_le h ψn jn) (abs_nonneg _)
      refine (mul_abs_le l1 b).trans ?_
      have q : ((j : ℝ) + 1) * d ^ 2 ≤ wt d (j + 1) := by
        unfold wt; push_cast; nlinarith [sq_nonneg d]
      have s1 := sq_nonneg (|x (j + 1) - x j| - d * |y (j + 1)|)
      have s2 : |x (j + 1) - x j| * (d * |y (j + 1)|) ≤ (x (j + 1) - x j) ^ 2 / 2 + d ^ 2 * y (j + 1) ^ 2 / 2 := by
        have := sq_abs (x (j + 1) - x j)
        have := sq_abs (y (j + 1))
        nlinarith
      calc ((j : ℝ) + 1) * |x (j + 1) - x j| * (E * d * K * |y (j + 1)|) = E * K * (((j : ℝ) + 1) * (|x (j + 1) - x j| * (d * |y (j + 1)|))) := by ring
        _ ≤ E * K * (((j : ℝ) + 1) * ((x (j + 1) - x j) ^ 2 / 2 + d ^ 2 * y (j + 1) ^ 2 / 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 j1.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg (y (j + 1)))]) (by positivity)
    · have b : |κ (j + 1 + 1) * (p₀ (j + 1) - p₀ j) + p₀ j * -(m (j + 1) * σ (j + 1)) - ((v₀ (j + 1) - rise d n m ψ₀ p₀ (j + 1)) - (v₀ j - rise d n m ψ₀ p₀ j))| ≤ A₁ * d := by
        have b1 : |κ (j + 1 + 1) * (p₀ (j + 1) - p₀ j)| ≤ c₁ * S * (M * d) := by
          rw [abs_mul]; exact mul_le_mul (hκ _ (by omega)) (e.slope j jn) (abs_nonneg _) (by positivity)
        have b2 : |p₀ j * -(m (j + 1) * σ (j + 1))| ≤ M * (E * d * (c₂ * S)) := by
          rw [abs_mul, abs_neg]; exact mul_le_mul (e.fast j jn.le) (hσ _ jn) (abs_nonneg _) M0
        refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) (r2 j jn)).trans_eq ?_)
        simp only [A₁]; ring
      refine (mul_abs_le l1 b).trans_eq (by ring)
    · have b : |speed d n m ψ p (j + 1) * y j| ≤ (1 + R * E * K) * |y j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (speed_le h ψn (by omega)) (abs_nonneg _)
      refine (mul_abs_le l2 b).trans ?_
      have s2 : |x j| * |y j| ≤ x j ^ 2 / 2 + y j ^ 2 / 2 := by
        have := sq_abs (x j)
        have := sq_abs (y j)
        nlinarith [sq_nonneg (|x j| - |y j|)]
      calc wt d j * |x j| * ((1 + R * E * K) * |y j|) = (1 + R * E * K) * (wt d j * (|x j| * |y j|)) := by ring
        _ ≤ (1 + R * E * K) * (wt d j * (x j ^ 2 / 2 + y j ^ 2 / 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 w.le) (by positivity)
        _ = _ := by ring
    · have b : |κ (j + 1) * p₀ j - (v₀ j - rise d n m ψ₀ p₀ j)| ≤ A₂ := by
        refine (abs_sub _ _).trans (add_le_add ?_ (r1 j jn))
        rw [abs_mul]
        refine (mul_le_mul (hκ _ (by omega)) (e.fast j jn.le) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (mul_abs_le l2 b).trans_eq (mul_comm _ _)
    · have b : |κ (j + 1) * (((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))) + j * (ψ₀ j - ψ₀ (j - 1)) * -(m j * σ j) + m j * σ j / 2| ≤ A₃ * wt d j := by
        have b1 : |κ (j + 1) * (((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1)))| ≤ c₁ * S * (M * wt d j) := by
          rw [abs_mul]; exact mul_le_mul (hκ _ (by omega)) (e.curved j jn) (abs_nonneg _) (by positivity)
        have b2 : |j * (ψ₀ j - ψ₀ (j - 1)) * -(m j * σ j)| ≤ M * (E * (c₂ * S)) * wt d j := by
          rw [abs_mul, abs_neg]
          refine (mul_le_mul (M' j jn) (hσ j jn.le) (abs_nonneg _) (by positivity)).trans ?_
          calc j * (M * d) * (E * d * (c₂ * S)) = M * (E * (c₂ * S)) * (j * d ^ 2) := by ring
            _ ≤ M * (E * (c₂ * S)) * wt d j := mul_le_mul_of_nonneg_left (by unfold wt; nlinarith [sq_nonneg d]) (by positivity)
        have b3 : |m j * σ j / 2| ≤ E / ρ * (c₂ * S) * wt d j := by
          rw [abs_div, abs_two]
          exact (half_le_self (abs_nonneg _)).trans (hσ' j jn.le)
        refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans_eq ?_)
        simp only [A₃]; ring
      refine (mul_abs_le le_rfl b).trans_eq (by ring)
    · have b : |-(wt d j * u₀ j - push d n m ψ₀ p₀ j)| ≤ θ * d := by rw [abs_neg]; exact r3 j jn
      refine (mul_abs_le (le_refl |y j|) b).trans ?_
      have q : d ^ 2 / 2 ≤ wt d j := by unfold wt; nlinarith [sq_nonneg d]
      have s1 := sq_nonneg (d * |y j| / 2 - θ)
      have := sq_abs (y j)
      nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg (y j))]
  refine (sum_le_sum one).trans ?_
  -- add up
  have t1 := link_sq h hS
  have t2 := high_sq h hS
  have t3 := fast_sq h hS
  have t3' : ∑ j ∈ range n, wt d (j + 1) * y (j + 1) ^ 2 ≤ S ^ 2 := by
    have a := sum_range_succ' (fun j => wt d j * y j ^ 2) n
    have b := sum_range_succ (fun j => wt d j * y j ^ 2) n
    have c : 0 ≤ wt d 0 * y 0 ^ 2 := mul_nonneg (wt_pos d0 0).le (sq_nonneg _)
    rw [yn] at b
    have t : ∑ j ∈ range n, wt d j * y j ^ 2 ≤ S ^ 2 := t3
    linarith
  have t4 := linked h S0 hS
  have t5 := weighed h S0 x t2
  have t6 := weighed h S0 y t3
  have A₁0 : 0 ≤ A₁ := by positivity
  have A₂0 : 0 ≤ A₂ := by positivity
  have A₃0 : 0 ≤ A₃ := by positivity
  have EK : 0 ≤ E * K := by positivity
  have QQ : 0 ≤ 1 + R * E * K := by positivity
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  have f1 := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right t1 two_pos.le) (div_le_div_of_nonneg_right t3' two_pos.le)) EK
  have f2 := mul_le_mul_of_nonneg_left t4 A₁0
  have f3 := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right t2 two_pos.le) (div_le_div_of_nonneg_right t3 two_pos.le)) QQ
  have f4 := mul_le_mul_of_nonneg_left t5 A₂0
  have f5 := mul_le_mul_of_nonneg_left t6 A₃0
  have f6 := div_le_div_of_nonneg_right t3 (two_pos.le : (0 : ℝ) ≤ 2)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add f1 f2) f3) f4) f5) (add_le_add f6 le_rfl)).trans ?_
  have θS : θ * (S * R) ≤ S ^ 2 / 2 + θ ^ 2 * R ^ 2 / 2 := by nlinarith [sq_nonneg (S - θ * R)]
  have pos : 0 ≤ M * (E * c₂) * R * S ^ 2 := by positivity
  have goal : E * K * (S ^ 2 / 2 + S ^ 2 / 2) + A₁ * (S * R) + (1 + R * E * K) * (S ^ 2 / 2 + S ^ 2 / 2) + A₂ * (S * R) + A₃ * (S * R) + (S ^ 2 / 2 + n * θ ^ 2)
      = (E * K + 3 * ((c₁ * M + M * (E * c₂)) * R) + (1 + R * E * K) + E / ρ * c₂ * R + 1 / 2) * S ^ 2 - M * (E * c₂) * R * S ^ 2 + 2 * (θ * (S * R)) + n * θ ^ 2 := by
    simp only [A₁, A₂, A₃]; ring
  rw [goal, apartC, ← SS]
  linarith
end main

#print axioms Laid.wide
#print axioms Laid.near
#print axioms root_sum
#print axioms link_sq
#print axioms high_sq
#print axioms fast_sq
#print axioms weights
#print axioms weighed
#print axioms linked
#print axioms inverse
#print axioms height
#print axioms expo
#print axioms cap
#print axioms above_near
#print axioms slow_le
#print axioms slow_near
#print axioms load_near
#print axioms speed_near
#print axioms load_le
#print axioms speed_le
#print axioms mul_abs_le
#print axioms sturdy
end Sturdy
