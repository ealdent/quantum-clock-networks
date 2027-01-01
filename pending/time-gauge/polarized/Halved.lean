import Rising
import Recovered

/- **Weights with square roots.** The strong limit theorem in `Rising` holds for all series that finitely many factors `1 - a z` come near to. This file shows that a power of such a factor, with any exponent, is of this kind. For the weight `|(1 - b z)(1 - b̄ z)| / |(1 - a z)(1 - ā z)|`, which belongs to the state with both polarizations, it gives the sum in the limit in closed form. -/
namespace Halved
open MeasureTheory Filter Topology Least Minors Pointed Szego Rising
open scoped ComplexConjugate Real

/-- **A geometric series is near to differences of factors**, with a rate that can be chosen. -/
theorem close (c : ℂ) {a : ℂ} {q : ℝ} (h2 : ‖a‖ < q) (q1 : q < 1) {ε : ℝ} (ε0 : 0 < ε) : ∃ f, Moves f ∧ ∀ k : ℕ, ‖c * a ^ (k + 1) - f k‖ ≤ ε * q ^ k := by
  obtain ⟨r, h1, r2⟩ := exists_between h2
  have r1 : r < 1 := r2.trans q1
  have ha : ‖a‖ < 1 := h2.trans q1
  have r0 : 0 < r := (norm_nonneg a).trans_lt h1
  have q0 : 0 < q := r0.trans r2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) ≤ B * q ^ k := by
    have t := tendsto_self_mul_const_pow_of_lt_one (r := r / q) (by positivity) ((div_lt_one q0).mpr r2)
    obtain ⟨B, hB⟩ := t.bddAbove_range
    refine ⟨B * q, fun k => ?_⟩
    have := hB ⟨k + 1, rfl⟩
    beta_reduce at this
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have big : Tendsto (fun N : ℕ => ‖a‖ * (1 + ‖c‖ / ((N : ℝ) + 1))) atTop (𝓝 ‖a‖) := by
    have : Tendsto (fun N : ℕ => ‖c‖ / ((N : ℝ) + 1)) atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using (this.const_add 1).const_mul ‖a‖
  have fine : Tendsto (fun N : ℕ => ‖c‖ ^ 2 / ((N : ℝ) + 1) * B) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => ‖c‖ ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using this.mul_const B
  obtain ⟨M, hM, hM'⟩ := ((big.eventually (gt_mem_nhds h1)).and (fine.eventually (gt_mem_nhds ε0))).exists
  let N : ℕ := M + 1
  let x : ℂ := c / (N : ℂ)
  have Nc : (N : ℝ) = (M : ℝ) + 1 := by simp [N]
  have nx : ‖x‖ = ‖c‖ / (N : ℝ) := by rw [norm_div, Complex.norm_natCast]
  have ax : ‖a‖ * (1 + ‖x‖) < r := by rw [nx, Nc]; exact hM
  have small : ‖a * (1 - x)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_one])) (norm_nonneg a)) (ax.trans r1)
  refine ⟨N • (factor (a * (1 - x)) + -factor a), ((moves_factor small).add (moves_factor ha).neg).times _, fun k => ?_⟩
  have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have N0' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have k0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have k0' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have e : c * a ^ (k + 1) - (N • (factor (a * (1 - x)) + -factor a)) k = (N / ((k + 1 : ℕ) : ℂ)) * a ^ (k + 1) * ((1 - x) ^ (k + 1) - 1 + ((k + 1 : ℕ) : ℂ) * x) := by
    rw [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, factor, factor, nsmul_eq_mul, mul_pow]
    have : c = N * x := by
      simp only [x]
      field_simp
    rw [this]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  have pn := power_near x (k + 1)
  have pw : ‖a‖ ^ (k + 1) * (1 + ‖x‖) ^ (k + 1) ≤ r ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ax.le _
  calc (N : ℝ) / ((k + 1 : ℕ) : ℝ) * ‖a‖ ^ (k + 1) * ‖(1 - x) ^ (k + 1) - 1 + ((k + 1 : ℕ) : ℂ) * x‖
      ≤ (N : ℝ) / ((k + 1 : ℕ) : ℝ) * ‖a‖ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ 2 * ‖x‖ ^ 2 * (1 + ‖x‖) ^ (k + 1)) := mul_le_mul_of_nonneg_left pn (by positivity)
    _ = ‖c‖ ^ 2 / (N : ℝ) * (((k + 1 : ℕ) : ℝ) * (‖a‖ ^ (k + 1) * (1 + ‖x‖) ^ (k + 1))) := by
        rw [nx]
        field_simp
    _ ≤ ‖c‖ ^ 2 / (N : ℝ) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by gcongr
    _ ≤ ‖c‖ ^ 2 / (N : ℝ) * (B * q ^ k) := mul_le_mul_of_nonneg_left (hB k) (by positivity)
    _ = (‖c‖ ^ 2 / ((M : ℝ) + 1) * B) * q ^ k := by rw [Nc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM'.le (by positivity)

/-- The difference of two powers. -/
theorem powers (x : ℝ) (x0 : 0 ≤ x) (k : ℕ) : (k + 1) * x ^ k ≤ (x + 1) ^ (k + 1) - x ^ (k + 1) ∧ (x + 1) ^ (k + 1) - x ^ (k + 1) ≤ (k + 1) * (x + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨l, u⟩ := ih
    have p0 : 0 ≤ x ^ k := by positivity
    have p1 : x ^ k ≤ (x + 1) ^ k := pow_le_pow_left₀ x0 (by linarith) k
    have p2 : x ^ (k + 1) ≤ (x + 1) ^ (k + 1) := pow_le_pow_left₀ x0 (by linarith) _
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (x + 1) ^ (k + 1 + 1) - x ^ (k + 1 + 1) = (x + 1) * ((x + 1) ^ (k + 1) - x ^ (k + 1)) + x ^ (k + 1) := by ring
    have a1 := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ x + 1)
    have a2 := mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ x + 1)
    have a3 : 0 ≤ (k + 1) * x ^ k := by positivity
    push_cast
    rw [e]
    constructor
    · calc (k + 1 + 1) * x ^ (k + 1) = x * ((k + 1) * x ^ k) + x ^ (k + 1) := by ring
        _ ≤ _ := by linarith
    · calc _ ≤ (x + 1) * ((k + 1) * (x + 1) ^ k) + (x + 1) ^ (k + 1) := by linarith
        _ = _ := by ring

/-- **The mean of powers.** -/
theorem mean_powers (m k : ℕ) : |((m + 1 : ℕ) : ℝ) ^ (k + 1) / (k + 1) - ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ) ^ k| ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have lo : ∀ m : ℕ, (m : ℝ) ^ (k + 1) ≤ (k + 1) * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ k := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := (powers m (Nat.cast_nonneg m) k).2
      rw [Finset.sum_range_succ, mul_add]
      push_cast at ih ⊢
      linarith
  have up : ∀ m : ℕ, (k + 1) * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ k ≤ (m : ℝ) ^ (k + 1) + (k + 1) * (m : ℝ) ^ k := fun m => by
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have := (powers m (Nat.cast_nonneg m) k).1
      rw [Finset.sum_range_succ, mul_add]
      push_cast at ih ⊢
      linarith
  have l := lo (m + 1)
  have u := up (m + 1)
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ k0
    rw [mul_sub, mul_div_cancel₀ _ k0.ne', mul_neg]
    linarith
  · have : ((m + 1 : ℕ) : ℝ) ^ (k + 1) / (k + 1) ≤ ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ) ^ k := by
      rw [div_le_iff₀ k0]
      linarith
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ k := by positivity
    linarith

theorem Moves.sum {κ : Type*} {s : Finset κ} {f : κ → ℕ → ℂ} (h : ∀ i ∈ s, Moves (f i)) : Moves (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rising.Moves.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The series of a logarithm with any factor in front.** -/
theorem near_power (c : ℂ) {a : ℂ} (ha : ‖a‖ < 1) : Near fun k => c * factor a k := by
  obtain ⟨q, h2, q1⟩ := exists_between ha
  have q0 : 0 < q := (norm_nonneg a).trans_lt h2
  have one : ∀ ε : ℝ, 0 < ε → ∃ f, Moves f ∧ ∀ k : ℕ, ‖c * factor a k - f k‖ ≤ ε * q ^ k := fun ε ε0 => by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖c‖ * ‖a‖ / (ε / 2))
    let s : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have s0 : ∀ i, 0 < s i := fun i => div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) m0
    have s1 : ∀ i ∈ Finset.range (m + 1), s i ≤ 1 := fun i hi => by
      rw [div_le_one m0]
      exact_mod_cast Finset.mem_range.mp hi
    have g : ∀ i ∈ Finset.range (m + 1), ∃ f, Moves f ∧ ∀ k : ℕ, ‖-c / (((m + 1 : ℕ) : ℝ) * s i : ℝ) * ((s i : ℂ) * a) ^ (k + 1) - f k‖ ≤ ε / 2 / ((m + 1 : ℕ) : ℝ) * q ^ k := fun i hi => by
      refine close _ ?_ q1 (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s0 i).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (s1 i hi)).trans_lt h2
    choose! f mf hf using g
    refine ⟨∑ i ∈ Finset.range (m + 1), f i, Moves.sum mf, fun k => ?_⟩
    have mid : ‖c * factor a k - ∑ i ∈ Finset.range (m + 1), -c / (((m + 1 : ℕ) : ℝ) * s i : ℝ) * ((s i : ℂ) * a) ^ (k + 1)‖ ≤ ε / 2 * q ^ k := by
      have mc : (((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m0.ne'
      have t : ∀ i, -c / (((m + 1 : ℕ) : ℝ) * s i : ℝ) * ((s i : ℂ) * a) ^ (k + 1) = -c * a ^ (k + 1) / (((m + 1 : ℕ) : ℝ) : ℂ) ^ (k + 1) * ((((i + 1 : ℕ) : ℝ) ^ k : ℝ) : ℂ) := fun i => by
        have i0 : (((i + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
        simp only [s, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, mul_pow, div_pow]
        field_simp
        ring
      have e : c * factor a k - ∑ i ∈ Finset.range (m + 1), -c / (((m + 1 : ℕ) : ℝ) * s i : ℝ) * ((s i : ℂ) * a) ^ (k + 1) = -c * a ^ (k + 1) / (((m + 1 : ℕ) : ℝ) : ℂ) ^ (k + 1) * ((((m + 1 : ℕ) : ℝ) ^ (k + 1) / (k + 1) - ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ) ^ k : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun i _ => t i, ← Finset.mul_sum, factor, Complex.ofReal_sub, mul_sub, Complex.ofReal_sum]
        congr 1
        have k0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
        rw [show ((k : ℝ) : ℂ) = (k : ℂ) from rfl]
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg m0.le]
      have b := mean_powers m k
      have aq : ‖a‖ ^ (k + 1) ≤ ‖a‖ * q ^ k := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2.le k) (norm_nonneg _)
      have small : ‖c‖ * ‖a‖ / ((m + 1 : ℕ) : ℝ) ≤ ε / 2 := by
        rw [div_lt_iff₀ (by positivity)] at hm
        rw [div_le_iff₀ m0]
        push_cast
        nlinarith
      calc ‖c‖ * ‖a‖ ^ (k + 1) / ((m + 1 : ℕ) : ℝ) ^ (k + 1) * _ ≤ ‖c‖ * ‖a‖ ^ (k + 1) / ((m + 1 : ℕ) : ℝ) ^ (k + 1) * ((m + 1 : ℕ) : ℝ) ^ k := mul_le_mul_of_nonneg_left b (by positivity)
        _ = ‖c‖ * ‖a‖ ^ (k + 1) / ((m + 1 : ℕ) : ℝ) := by
          rw [pow_succ ((m + 1 : ℕ) : ℝ)]
          field_simp
        _ ≤ ‖c‖ * (‖a‖ * q ^ k) / ((m + 1 : ℕ) : ℝ) := by gcongr
        _ = ‖c‖ * ‖a‖ / ((m + 1 : ℕ) : ℝ) * q ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)
    have far : ‖∑ i ∈ Finset.range (m + 1), -c / (((m + 1 : ℕ) : ℝ) * s i : ℝ) * ((s i : ℂ) * a) ^ (k + 1) - (∑ i ∈ Finset.range (m + 1), f i) k‖ ≤ ε / 2 * q ^ k := by
      rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun i hi => hf i hi k).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have := norm_add_le_of_le mid far
    rw [sub_add_sub_cancel] at this
    linarith
  choose f mf hf using fun j : ℕ => one (1 / ((j : ℝ) + 1)) (by positivity)
  exact ⟨f, fun j => 1 / ((j : ℝ) + 1), q, q0, q1, mf, tendsto_one_div_add_atTop_nhds_zero_nat, hf⟩

/-- The series of the logarithm of `√((1 - b z)(1 - b̄ z) / ((1 - a z)(1 - ā z)))`. -/
noncomputable def bow (a b : ℂ) (k : ℕ) : ℂ := (factor b k + factor (conj b) k - factor a k - factor (conj a) k) / 2

section bow
variable {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
include ha hb

theorem bow_near : Near (bow a b) := by
  have e : bow a b = ((fun k => (1 / 2 : ℂ) * factor b k) + fun k => (1 / 2 : ℂ) * factor (conj b) k) + ((fun k => (-(1 / 2) : ℂ) * factor a k) + fun k => (-(1 / 2) : ℂ) * factor (conj a) k) := funext fun k => by
    simp only [bow, Pi.add_apply]
    ring
  rw [e]
  exact ((near_power _ hb).add (near_power _ (by rwa [RCLike.norm_conj]))).add ((near_power _ ha).add (near_power _ (by rwa [RCLike.norm_conj])))

omit ha hb in
theorem factor_conj (a : ℂ) (k : ℕ) : conj (factor a k) = factor (conj a) k := by simp [factor]

omit ha hb in
theorem bow_real (a b : ℂ) (k : ℕ) : conj (bow a b k) = bow a b k := by
  simp only [bow, map_div₀, map_sub, map_add, factor_conj, Complex.conj_conj, map_ofNat]
  ring

/-- **The square of the function.** -/
theorem bow_lift {z : ℂ} (hz : ‖z‖ ≤ 1) : lift (bow a b) z ^ 2 * ((1 - a * z) * (1 - conj a * z)) = (1 - b * z) * (1 - conj b * z) := by
  have ha' : ‖conj a‖ < 1 := by rwa [RCLike.norm_conj]
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have f := (bow_near ha hb).fast
  have e : (bow a b + bow a b) + (factor a + factor (conj a)) = factor b + factor (conj b) := funext fun k => by
    simp only [bow, Pi.add_apply]
    ring
  have l := congrArg (fun β => lift β z) e
  beta_reduce at l
  rwa [lift_add (f.add f) ((factor_fast ha).add (factor_fast ha')) hz, lift_add f f hz, lift_add (factor_fast ha) (factor_fast ha') hz, lift_add (factor_fast hb) (factor_fast hb') hz, lift_factor ha hz, lift_factor ha' hz, lift_factor hb hz, lift_factor hb' hz, ← pow_two] at l

theorem bow_norm {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖lift (bow a b) z‖ ^ 2 * (‖1 - a * z‖ * ‖1 - conj a * z‖) = ‖1 - b * z‖ * ‖1 - conj b * z‖ := by
  rw [← norm_pow, ← norm_mul, ← norm_mul, ← norm_mul, bow_lift ha hb hz]

omit ha hb in
theorem gap_norm (b : ℂ) (hb : ‖b‖ < 1) : ‖1 - conj b * b‖ = 1 - ‖b‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (gap_pos hb).le]

/-- The value at `b`. -/
theorem bow_point : ‖lift (bow a b) b‖ ^ 2 * (‖1 - a * b‖ * ‖1 - conj a * b‖) = ‖1 - b ^ 2‖ * (1 - ‖b‖ ^ 2) := by
  rw [bow_norm ha hb hb.le, gap_norm b hb, pow_two b]

/-- **The sum in the limit theorem, in closed form.** -/
theorem bow_energy : Real.exp (-(4 * energy (bow a b))) * (‖1 - a * b‖ * ‖1 - conj a * b‖) ^ 4 = (‖1 - b ^ 2‖ * (1 - ‖b‖ ^ 2) * (‖1 - a ^ 2‖ * (1 - ‖a‖ ^ 2))) ^ 2 := by
  have ha' : ‖conj a‖ < 1 := by rwa [RCLike.norm_conj]
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have small : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x * y‖ < 1 := fun hx hy => by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hx hy.le
  have f := (bow_near ha hb).fast
  let γ : ℕ → ℂ := fun k => ((-(4 * (((k : ℝ) + 1) * ‖bow a b k‖ ^ 2)) : ℝ) : ℂ)
  let P : ℕ → ℂ := (factor (a * b) + factor (a * conj b)) + (factor (conj a * b) + factor (conj a * conj b))
  let Q : ℕ → ℂ := (factor (b * b) + factor (conj b * conj b)) + (factor (b * conj b) + factor (b * conj b)) + ((factor (a * a) + factor (conj a * conj a)) + (factor (a * conj a) + factor (a * conj a)))
  have fP : Fast P := ((factor_fast (small ha hb)).add (factor_fast (small ha hb'))).add ((factor_fast (small ha' hb)).add (factor_fast (small ha' hb')))
  have fQ : Fast Q := (((factor_fast (small hb hb)).add (factor_fast (small hb' hb'))).add ((factor_fast (small hb hb')).add (factor_fast (small hb hb')))).add (((factor_fast (small ha ha)).add (factor_fast (small ha' ha'))).add ((factor_fast (small ha ha')).add (factor_fast (small ha ha'))))
  have e : γ = Q - (P + P) := funext fun k => by
    have c : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have sq : ((‖bow a b k‖ ^ 2 : ℝ) : ℂ) = bow a b k * bow a b k := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, bow_real]
    have g : γ k = -(4 * (((k : ℂ) + 1) * (bow a b k * bow a b k))) := by
      rw [← sq]
      simp only [γ]
      push_cast
      ring
    rw [g]
    simp only [Pi.sub_apply, Pi.add_apply, P, Q, bow, factor, mul_pow]
    field_simp
    ring
  have s : ser γ 1 = ((-(4 * energy (bow a b)) : ℝ) : ℂ) := by
    simp only [ser, one_pow, mul_one, γ]
    rw [← Complex.ofReal_tsum, tsum_neg, tsum_mul_left]
    rfl
  have fγ : Fast γ := e ▸ fQ.sub (fP.add fP)
  have k : γ + (P + P) = Q := by rw [e, sub_add_cancel]
  have o : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  have l := congrArg (fun β => ‖lift β 1‖) k
  have F : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ < 1 → lift (factor (x * y)) 1 = 1 - x * y := fun hx hy => by rw [lift_factor (small hx hy) o, mul_one]
  have lP : lift P 1 = (1 - a * b) * (1 - a * conj b) * ((1 - conj a * b) * (1 - conj a * conj b)) := by
    rw [lift_add ((factor_fast (small ha hb)).add (factor_fast (small ha hb'))) ((factor_fast (small ha' hb)).add (factor_fast (small ha' hb'))) o, lift_add (factor_fast (small ha hb)) (factor_fast (small ha hb')) o, lift_add (factor_fast (small ha' hb)) (factor_fast (small ha' hb')) o, F ha hb, F ha hb', F ha' hb, F ha' hb']
  have half : ∀ {x : ℂ}, ‖x‖ < 1 → lift ((factor (x * x) + factor (conj x * conj x)) + (factor (x * conj x) + factor (x * conj x))) 1 = (1 - x * x) * (1 - conj x * conj x) * ((1 - x * conj x) * (1 - x * conj x)) := fun {x} hx => by
    have hx' : ‖conj x‖ < 1 := by rwa [RCLike.norm_conj]
    rw [lift_add ((factor_fast (small hx hx)).add (factor_fast (small hx' hx'))) ((factor_fast (small hx hx')).add (factor_fast (small hx hx'))) o, lift_add (factor_fast (small hx hx)) (factor_fast (small hx' hx')) o, lift_add (factor_fast (small hx hx')) (factor_fast (small hx hx')) o, F hx hx, F hx' hx', F hx hx']
  have lQ : lift Q 1 = (1 - b * b) * (1 - conj b * conj b) * ((1 - b * conj b) * (1 - b * conj b)) * ((1 - a * a) * (1 - conj a * conj a) * ((1 - a * conj a) * (1 - a * conj a))) := by
    rw [lift_add (((factor_fast (small hb hb)).add (factor_fast (small hb' hb'))).add ((factor_fast (small hb hb')).add (factor_fast (small hb hb')))) (((factor_fast (small ha ha)).add (factor_fast (small ha' ha'))).add ((factor_fast (small ha ha')).add (factor_fast (small ha ha')))) o, half hb, half ha]
  have flip : ∀ x y : ℂ, ‖1 - conj x * conj y‖ = ‖1 - x * y‖ := fun x y => by rw [← RCLike.norm_conj (1 - x * y), map_sub, map_mul, map_one]
  have n1 := flip a b
  have n2 : ‖1 - a * conj b‖ = ‖1 - conj a * b‖ := by simpa using flip (conj a) b
  have n3 := flip a a
  have n4 := flip b b
  have n5 := gap_norm a ha
  have n6 := gap_norm b hb
  rw [mul_comm] at n5 n6
  beta_reduce at l
  rw [lift_add fγ (fP.add fP) o, lift_add fP fP o, lP, lQ, lift, s, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at l
  simp only [norm_mul, n1, n2, n3, n4, n5, n6] at l
  rw [pow_two b, pow_two a]
  linear_combination l
end bow

#print axioms close
#print axioms powers
#print axioms mean_powers
#print axioms Moves.sum
#print axioms near_power
#print axioms bow_near
#print axioms factor_conj
#print axioms bow_real
#print axioms bow_lift
#print axioms bow_norm
#print axioms gap_norm
#print axioms bow_point
#print axioms bow_energy
end Halved
