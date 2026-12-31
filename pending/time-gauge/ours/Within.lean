import Realclocks

/- **A clock that is one thing inside the universe.** In `Realclocks` a hand may be another operator at each value of the label. Then the label itself can play the clock, even in an empty universe. Here the hand is one thing. In `time` it is one fixed operator `b`, the same at all times, and nothing is added to the universe. Only the state `ψ t` changes, in any way. When the label `t` is left out, all that remains is the average over the stretch. This page shows that the hand alone divides this average into moments, and that everything shows in each moment what it showed at that time. In `anywhere` the same is shown for any spacetime, where one thing may be another operator on each slice. -/
namespace Within
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Ourtime Realclocks Instants Accord ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T : ℝ} [Fact (0 < T)]

/-- **What a clock shows.** At the label `t` between `0` and `T` the universe is in the state `ψ t`, and `b t` is the operator that stands for the hand. It shows the angle `ω t` up to `δ`. No law is asked for. For a clock that is one fixed thing, `b t` is the same operator for all labels, `fun _ => b`. This is so in `time`. In `anywhere` the hand is one thing, but the operators that stand for it may differ from label to label. -/
structure Clock (b : ℝ → V →L[ℂ] V) (ψ : ℝ → V) (T ω δ : ℝ) : Prop where
  one : ∀ t, 0 ≤ t → t < T → ‖ψ t‖ = 1
  small : ∀ t, 0 ≤ t → t < T → ‖b t‖ ≤ 1
  shows : ∀ t, 0 ≤ t → t < T → ‖b t (ψ t) - turn (ω * t) • ψ t‖ ≤ δ
  runs : ω ≠ 0
  round : ∃ m : ℤ, ω * T = 2 * Real.pi * m

/-- **The question "is it the moment `z`?"** It is one operator inside the universe, made from the hand `b` and from nothing else. -/
noncomputable def ask (b : V →L[ℂ] V) (K : ℕ) (z : ℂ) : V →L[ℂ] V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • b ^ l

/-- What `B` shows on average over the stretch, if `M` has been asked before. With `M = 1` this is the state of the universe without a label. -/
noncomputable def given (T : ℝ) [Fact (0 < T)] (ψ : ℝ → V) (M B : ℝ → V →L[ℂ] V) : ℂ := overall fun g : AddCircle T => ⟪M (Anyhow.when g) (ψ (Anyhow.when g)), B (Anyhow.when g) (M (Anyhow.when g) (ψ (Anyhow.when g)))⟫_ℂ

variable {b : ℝ → V →L[ℂ] V} {ψ : ℝ → V} {ω δ : ℝ} {K : ℕ} {z : ℂ}

/-- The direction in which a perfect hand points at the label, seen from `z`. -/
noncomputable def aim (T : ℝ) [Fact (0 < T)] (ω : ℝ) (z : ℂ) (g : AddCircle T) : ℂ := conj z * turn (ω * Anyhow.when g)

theorem aim_norm (hz : ‖z‖ = 1) (g : AddCircle T) : ‖aim T ω z g‖ = 1 := by rw [aim, norm_mul, RCLike.norm_conj, hz, turn_norm, one_mul]

/-- The weights of a moment add up to one. -/
theorem unit (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hz : ‖z‖ = 1) {n : ℕ} (hn : n ≠ 0) : overall (fun g : AddCircle T => ((‖Peaked.kernel n (aim T ω z g)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
  have hd := ideal_held (T := T) ω (1 : ℂ) n hz
  have i : ⟪ideal (T := T) ω (1 : ℂ) n z, ideal ω (1 : ℂ) n z⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ideal_norm norm_one runs round hz hn]; simp
  rw [ideal_as, as_inner hd hd] at i
  rw [← i]
  refine congrArg overall (funext fun g => ?_)
  rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_one, mul_one, aim]
  push_cast
  rfl

section clock
variable (h : Clock b ψ T ω δ)
include h

theorem Clock.pos : 0 ≤ δ := (norm_nonneg _).trans (h.shows 0 le_rfl Fact.out)

theorem Clock.at_one (g : AddCircle T) : ‖ψ (Anyhow.when g)‖ = 1 := h.one _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2

theorem Clock.at_small (g : AddCircle T) : ‖b (Anyhow.when g)‖ ≤ 1 := h.small _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2

theorem Clock.at_shows (g : AddCircle T) : ‖b (Anyhow.when g) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) • ψ (Anyhow.when g)‖ ≤ δ := h.shows _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2

/-- The history, weighted with the moment `z`. -/
theorem Clock.peak_held (hz : ‖z‖ = 1) (n : ℕ) : Held fun g : AddCircle T => Peaked.kernel n (aim T ω z g) • ψ (Anyhow.when g) := ⟨(√n)⁻¹ * n, fun g => by
  rw [norm_smul, h.at_one, mul_one]
  exact Peaked.kernel_le n (aim_norm hz g)⟩

theorem Clock.peak_norm (hz : ‖z‖ = 1) {n : ℕ} (hn : n ≠ 0) : ‖as fun g : AddCircle T => Peaked.kernel n (aim T ω z g) • ψ (Anyhow.when g)‖ = 1 := by
  have hd := h.peak_held hz n
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [as_sq hd, one_pow, show (1 : ℝ) = (1 : ℂ).re from rfl, ← unit (T := T) h.runs h.round hz hn]
  refine congrArg (fun f => (overall f).re) (funext fun g => ?_)
  rw [inner_self_eq_norm_sq_to_K, norm_smul, h.at_one, mul_one]
  push_cast
  rfl

theorem Clock.asked_held {M : ℝ → V →L[ℂ] V} {C : ℝ} (hM : ∀ t, 0 ≤ t → t < T → ‖M t‖ ≤ C) : Held fun g : AddCircle T => M (Anyhow.when g) (ψ (Anyhow.when g)) := ⟨C, fun g => by
  have := (M (Anyhow.when g)).le_of_opNorm_le (hM _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2) (ψ (Anyhow.when g))
  rwa [h.at_one, mul_one] at this⟩

omit h [Fact (0 < T)] in
theorem ask_small {b : V →L[ℂ] V} (small : ‖b‖ ≤ 1) (K : ℕ) (hz : ‖z‖ = 1) : ‖ask b K z‖ ≤ (√K)⁻¹ * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
  gcongr
  refine (norm_sum_le_of_le _ fun l _ => (?_ : _ ≤ ‖v‖)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
  exact Foretold.pow_small (fun v => (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)) l v

theorem Clock.ask_held (hz : ‖z‖ = 1) (K : ℕ) : Held fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g)) := h.asked_held (M := fun t => ask (b t) K z) fun t t0 tT => ask_small (h.small t t0 tT) K hz

theorem Clock.pow_held (l : ℕ) : Held fun g : AddCircle T => (b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)) := ⟨1, fun g => (Foretold.pow_small (fun v => ((b (Anyhow.when g)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.at_small g))) l _).trans_eq (h.at_one g)⟩

omit h in
/-- What `B` does with a bounded history. -/
theorem then_held {B : ℝ → V →L[ℂ] V} {c : ℝ} (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) {f : AddCircle T → V} (hf : Held f) : Held fun g : AddCircle T => B (Anyhow.when g) (f g) := by simpa using (bounded (T := T) hB).pushed hf 0

omit h [Fact (0 < T)] in
/-- After `l` readings: what is wrong comes from the single readings, one after the other. -/
theorem steps (b : V →L[ℂ] V) (w : ℂ) (v : V) (l : ℕ) : (b ^ l) v - w ^ l • v = ∑ j ∈ Finset.range l, w ^ (l - 1 - j) • (b ^ j) (b v - w • v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, show l + 1 - 1 - l = 0 by omega, pow_zero, one_smul]
    have e : ∑ j ∈ Finset.range l, w ^ (l + 1 - 1 - j) • (b ^ j) (b v - w • v) = w • ∑ j ∈ Finset.range l, w ^ (l - 1 - j) • (b ^ j) (b v - w • v) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_smul, ← pow_succ', show l + 1 - 1 - j = l - 1 - j + 1 by have := Finset.mem_range.mp hj; omega]
    rw [e, ← ih, map_sub, map_smul, show (b ^ l) (b v) = (b ^ (l + 1)) v by rw [pow_succ]; rfl, smul_sub, smul_smul, ← pow_succ']
    abel

omit h [Fact (0 < T)] in
/-- The question for a moment, compared with the weights of the moment. -/
theorem ask_sub (b : V →L[ℂ] V) (w : ℂ) (v : V) (K : ℕ) (z : ℂ) : ask b K z v - Peaked.kernel K (conj z * w) • v = (((√K)⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.range K, (((√(K - (j + 1) : ℕ) : ℝ) : ℂ) * Peaked.kernel (K - (j + 1)) (conj z * w)) • conj z ^ (j + 1) • (b ^ j) (b v - w • v) := by
  have a : ask b K z v - Peaked.kernel K (conj z * w) • v = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • ((b ^ l) v - w ^ l • v) := by
    rw [ask, Peaked.kernel, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, mul_smul, ← smul_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [ContinuousLinearMap.smul_apply, mul_pow, mul_smul, smul_sub]
  have k : ∀ (n : ℕ) (x : ℂ), ((√n : ℝ) : ℂ) * Peaked.kernel n x = ∑ m ∈ Finset.range n, x ^ m := fun n x => by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · simp
    · have : (0 : ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast n0)
      rw [Peaked.kernel, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ this.ne', Complex.ofReal_one, one_mul]
  rw [a]
  refine congrArg _ ?_
  simp only [steps, Finset.smul_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [k, Finset.sum_smul, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, smul_smul, show j + 1 + m - 1 - j = m by omega]
  congr 1
  ring

/-- **The clock alone answers which moment it is.** Ask the universe with the hand `b` for the moment `z`, at all labels at once. The history is then weighted with the moment `z`, up to `(K - 1) δ`, and otherwise left as it was. -/
theorem Clock.close (hK : K ≠ 0) (hz : ‖z‖ = 1) : ‖as (fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))) - as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)‖ ≤ (K - 1) * δ := by
  have δ0 := h.pos
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr k0
  let y : ℕ → AddCircle T → V := fun j g => (((√(K - (j + 1) : ℕ) : ℝ) : ℂ) * Peaked.kernel (K - (j + 1)) (aim T ω z g)) • conj z ^ (j + 1) • (b (Anyhow.when g) ^ j) (b (Anyhow.when g) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) • ψ (Anyhow.when g))
  have pw : ∀ (g : AddCircle T) j v, ‖(b (Anyhow.when g) ^ j) v‖ ≤ ‖v‖ := fun g j v => Foretold.pow_small (fun v => ((b (Anyhow.when g)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.at_small g))) j v
  have le : ∀ j g, ‖y j g‖ ≤ √(K - (j + 1) : ℕ) * δ * ‖Peaked.kernel (K - (j + 1)) (aim T ω z g) • ψ (Anyhow.when g)‖ := fun j g => by
    simp only [y]
    rw [norm_smul, norm_mul, norm_smul, norm_smul, h.at_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
    have := (pw g j _).trans (h.at_shows g)
    calc _ ≤ √(K - (j + 1) : ℕ) * ‖Peaked.kernel (K - (j + 1)) (aim T ω z g)‖ * δ := by gcongr
      _ = _ := by ring
  have hy : ∀ j, Held (y j) := fun j => by
    obtain ⟨C, hC⟩ := h.peak_held hz (K - (j + 1))
    exact ⟨√(K - (j + 1) : ℕ) * δ * C, fun g => (le j g).trans (by gcongr; exact hC g)⟩
  have ny : ∀ j, ‖as (y j)‖ ≤ √(K - (j + 1) : ℕ) * δ := fun j => by
    have a := as_mono (hy j) (h.peak_held hz _) (by positivity) (le j)
    rcases Nat.eq_zero_or_pos (K - (j + 1)) with e | e
    · rw [e] at a ⊢
      simpa using a
    · rwa [h.peak_norm hz e.ne', mul_one] at a
  have e : as (fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))) - as (fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.range K, as (y j) := by
    rw [← as_sub (h.ask_held hz K) (h.peak_held hz K), ← as_sum _ hy, ← as_smul]
    · refine congrArg as (funext fun g => ?_)
      exact ask_sub (b (Anyhow.when g)) _ _ K z
    · choose C hC using hy
      exact ⟨∑ j ∈ Finset.range K, C j, fun g => norm_sum_le_of_le _ fun j _ => hC j g⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  rw [e, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg s0.le, Finset.sum_range_succ]
  have last : ‖as (y n)‖ ≤ 0 := (ny n).trans_eq (by simp)
  have sum : ‖∑ j ∈ Finset.range n, as (y j)‖ ≤ n * (√((n.succ : ℕ) : ℝ) * δ) := by
    refine (norm_sum_le_of_le _ fun j _ => (ny j).trans (?_ : _ ≤ √((n.succ : ℕ) : ℝ) * δ)).trans_eq ?_
    · gcongr
      omega
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ (√((n.succ : ℕ) : ℝ))⁻¹ * (n * (√((n.succ : ℕ) : ℝ) * δ) + 0) := by gcongr; exact (norm_add_le _ _).trans (add_le_add sum last)
    _ = _ := by push_cast at s0 ⊢; field_simp; ring

/-- What is asked in the moment `z` is the average with the weights of the moment, up to `c (2 ε + ε²)` with `ε = (K - 1) δ`. -/
theorem Clock.weighted (hK : K ≠ 0) (hz : ‖z‖ = 1) {B : ℝ → V →L[ℂ] V} {c : ℝ} (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) :
    ‖given T ψ (fun t => ask (b t) K z) B - overall fun g : AddCircle T => ((‖Peaked.kernel K (aim T ω z g)‖ ^ 2 : ℝ) : ℂ) * ⟪ψ (Anyhow.when g), B (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ‖ ≤ c * (2 * ((K - 1) * δ) + ((K - 1) * δ) ^ 2) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hB 0 le_rfl Fact.out)
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have ε0 : 0 ≤ (K - 1) * δ := mul_nonneg (by linarith) h.pos
  have hx := h.ask_held hz K
  have hy := h.peak_held hz K
  have hWx : Held fun g : AddCircle T => B (Anyhow.when g) (ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))) := then_held hB hx
  have hWy : Held fun g : AddCircle T => B (Anyhow.when g) (Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)) := then_held hB hy
  have d := h.close hK hz
  set x := as fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g)) with ex
  set y := as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g) with ey
  have ny : ‖y‖ = 1 := h.peak_norm hz hK
  have nx : ‖x‖ ≤ 1 + (K - 1) * δ := by
    have := norm_add_le y (x - y)
    rw [add_sub_cancel, ny] at this
    linarith
  have a : given T ψ (fun t => ask (b t) K z) B = ⟪x, whole B x⟫_ℂ := by rw [ex, whole_as hB hx, as_inner hx hWx]; rfl
  have a' : overall (fun g : AddCircle T => ((‖Peaked.kernel K (aim T ω z g)‖ ^ 2 : ℝ) : ℂ) * ⟪ψ (Anyhow.when g), B (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ) = ⟪y, whole B y⟫_ℂ := by
    rw [ey, whole_as hB hy, as_inner hy hWy]
    refine congrArg overall (funext fun g => ?_)
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have W : ∀ v, ‖whole (T := T) B v‖ ≤ c * ‖v‖ := fun v => (whole (T := T) B).le_of_opNorm_le (whole_small hB) v
  have e : ⟪x, whole B x⟫_ℂ - ⟪y, whole B y⟫_ℂ = ⟪x - y, whole B x⟫_ℂ + ⟪y, whole B (x - y)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [a, a', e]
  have p1 : ‖⟪x - y, whole B x⟫_ℂ‖ ≤ (K - 1) * δ * (c * (1 + (K - 1) * δ)) := (norm_inner_le_norm _ _).trans (mul_le_mul d ((W x).trans (by gcongr)) (norm_nonneg _) ε0)
  have p2 : ‖⟪y, whole B (x - y)⟫_ℂ‖ ≤ 1 * (c * ((K - 1) * δ)) := (norm_inner_le_norm _ _).trans (by rw [ny]; exact mul_le_mul_of_nonneg_left ((W _).trans (by gcongr)) zero_le_one)
  refine (norm_add_le _ _).trans ((add_le_add p1 p2).trans_eq ?_)
  ring

/-- **All moments weigh the same.** The mean square of the answer to the question for a moment is one, up to `2 ε + ε²`. -/
theorem Clock.equal (hK : K ≠ 0) (hz : ‖z‖ = 1) : ‖given T ψ (fun t => ask (b t) K z) 1 - 1‖ ≤ 2 * ((K - 1) * δ) + ((K - 1) * δ) ^ 2 := by
  have a := h.weighted hK hz (B := 1) (c := 1) (fun _ _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
  have e : overall (fun g : AddCircle T => ((‖Peaked.kernel K (aim T ω z g)‖ ^ 2 : ℝ) : ℂ) * ⟪ψ (Anyhow.when g), (1 : ℝ → V →L[ℂ] V) (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ) = 1 := by
    rw [← unit (T := T) h.runs h.round hz hK]
    refine congrArg overall (funext fun g => ?_)
    rw [Pi.one_apply, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, h.at_one]
    simp
  rwa [e, one_mul] at a

/-- **In each moment everything shows what it showed at that time.** `B` is any operator of size at most `c`. Let its average change by at most `η` while the hand should turn by at most `r`. Ask with the hand for the moment of the time `s`, at all labels at once. Then the average of `B` is the one at the time `s`, up to `η + 16 c / (K r) + c (2 ε + ε²)` with `ε = (K - 1) δ`. -/
theorem Clock.everything (hK : K ≠ 0) {B : ℝ → V →L[ℂ] V} {c s r η : ℝ} (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) (s0 : 0 ≤ s) (sT : s < T) (r0 : 0 < r) (η0 : 0 ≤ η)
    (steady : ∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪ψ t, B t (ψ t)⟫_ℂ - ⟪ψ s, B s (ψ s)⟫_ℂ‖ ≤ η) :
    ‖given T ψ (fun t => ask (b t) K (turn (ω * s))) B - ⟪ψ s, B s (ψ s)⟫_ℂ‖ ≤ η + 16 * c / (K * r) + c * (2 * ((K - 1) * δ) + ((K - 1) * δ) ^ 2) := by
  set z := turn (ω * s) with hz'
  have hz : ‖z‖ = 1 := turn_norm _
  have zz : conj z * z = 1 := Imperfect.conj_turn _
  have size : ∀ t, 0 ≤ t → t < T → ‖⟪ψ t, B t (ψ t)⟫_ℂ‖ ≤ c := fun t t0 tT => by
    refine (norm_inner_le_norm _ _).trans ?_
    have := (B t).le_of_opNorm_le (hB t t0 tT) (ψ t)
    rw [h.one t t0 tT, mul_one] at this
    rwa [h.one t t0 tT, one_mul]
  have read : Peaked.Reading (aim T ω z) := by
    refine ⟨aim_norm hz, fun l hl => ⟨((Real.pi / (ω * l) : ℝ) : AddCircle T), -1, by norm_num, fun g => ?_⟩⟩
    have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    have := h.runs
    have t : turn (ω * (Real.pi / (ω * l))) ^ l = -1 := by
      rw [turn, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      rw [← mul_assoc]
      congr 1
      norm_cast
      field_simp
    rw [aim, aim, shifted h.round, ← mul_assoc, mul_pow _ (turn (ω * (Real.pi / (ω * l)))), t]
    ring
  have a := Peaked.sharp read hK (unit h.runs h.round hz hK) (b := fun g => ⟪ψ (Anyhow.when g), B (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ) r0 η0 (fun g => size _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2) (size s s0 sT) fun g hg => steady _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2 (by
    have : aim T ω z g - 1 = conj z * (turn (ω * Anyhow.when g) - z) := by rw [aim]; linear_combination zz
    rwa [this, norm_mul, RCLike.norm_conj, hz, one_mul] at hg)
  have w := h.weighted hK hz hB
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add w a).trans_eq (add_comm _ _))

/-- **In each moment every other clock shows this moment.** `b'` is another clock with the error `δ'`. Ask the first clock for the moment `z`. Then the root mean square of what is wrong with the other one is at most `δ' + 2 (K - 1) δ + 2 / √K`. -/
theorem Clock.others {b' : ℝ → V →L[ℂ] V} {δ' : ℝ} (h' : Clock b' ψ T ω δ') (hK : K ≠ 0) (hz : ‖z‖ = 1) :
    (overall fun g : AddCircle T => ((‖b' (Anyhow.when g) (ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))) - z • ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))‖ ^ 2 : ℝ) : ℂ)).re ≤ (δ' + 2 * ((K - 1) * δ) + 2 / √K) ^ 2 := by
  have hs : ∀ t, 0 ≤ t → t < T → ‖(fun t : ℝ => b' t - z • (1 : V →L[ℂ] V)) t‖ ≤ 2 := fun t t0 tT => by
    refine (norm_sub_le _ _).trans ?_
    have o : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    rw [norm_smul, hz, one_mul]
    linarith [h'.small t t0 tT]
  have hx := h.ask_held hz K
  have hy := h.peak_held hz K
  have ho := then_held hs hx
  have d := h.close hK hz
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have p1 : ∀ g : AddCircle T, ‖Peaked.kernel K (aim T ω z g) • (b' (Anyhow.when g) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) • ψ (Anyhow.when g))‖ ≤ δ' * ‖Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)‖ := fun g => by
    rw [norm_smul, norm_smul, h.at_one, mul_one, mul_comm]
    gcongr
    exact h'.at_shows g
  have p2 : ∀ g : AddCircle T, ‖(Peaked.kernel K (aim T ω z g) * (turn (ω * Anyhow.when g) - z)) • ψ (Anyhow.when g)‖ ≤ 2 / √K := fun g => by
    rw [norm_smul, h.at_one, mul_one, norm_mul, show turn (ω * Anyhow.when g) - z = z * (aim T ω z g - 1) by rw [aim]; linear_combination (-turn (ω * Anyhow.when g)) * zz, norm_mul, hz, one_mul]
    exact Peaked.kernel_far K (aim_norm hz g)
  have h2 : Held fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • (b' (Anyhow.when g) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) • ψ (Anyhow.when g)) := by
    obtain ⟨C, hC⟩ := hy
    exact ⟨δ' * C, fun g => (p1 g).trans (by have := h'.pos; gcongr; exact hC g)⟩
  have h3 : Held fun g : AddCircle T => (Peaked.kernel K (aim T ω z g) * (turn (ω * Anyhow.when g) - z)) • ψ (Anyhow.when g) := ⟨_, p2⟩
  have peak : ‖whole (fun t => b' t - z • (1 : V →L[ℂ] V)) (as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g))‖ ≤ δ' + 2 / √K := by
    have e : whole (fun t => b' t - z • (1 : V →L[ℂ] V)) (as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)) = (as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • (b' (Anyhow.when g) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) • ψ (Anyhow.when g))) + as fun g : AddCircle T => (Peaked.kernel K (aim T ω z g) * (turn (ω * Anyhow.when g) - z)) • ψ (Anyhow.when g) := by
      rw [whole_as hs hy, ← as_add h2 h3]
      refine congrArg as (funext fun g => ?_)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul]
      module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (as_le (by positivity) p2))
    have := as_mono h2 hy h'.pos p1
    rwa [h.peak_norm hz hK, mul_one] at this
  have W := (whole (T := T) fun t => b' t - z • (1 : V →L[ℂ] V)).le_of_opNorm_le (whole_small hs) ((as fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g))) - as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g))
  rw [map_sub] at W
  have n : ‖whole (fun t => b' t - z • (1 : V →L[ℂ] V)) (as fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g)))‖ ≤ δ' + 2 * ((K - 1) * δ) + 2 / √K := by
    have t := norm_sub_norm_le (whole (fun t => b' t - z • (1 : V →L[ℂ] V)) (as fun g : AddCircle T => ask (b (Anyhow.when g)) K z (ψ (Anyhow.when g)))) (whole (fun t => b' t - z • (1 : V →L[ℂ] V)) (as fun g : AddCircle T => Peaked.kernel K (aim T ω z g) • ψ (Anyhow.when g)))
    linarith
  rw [whole_as hs hx] at n
  have sq := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [as_sq ho] at sq
  refine le_of_eq_of_le (congrArg (fun f => (overall f).re) (funext fun g => ?_)) sq
  rw [inner_self_eq_norm_sq_to_K]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  push_cast
  rfl

/-- The error of the hand after `l` readings. -/
theorem Clock.often (l : ℕ) (g : AddCircle T) : ‖(b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)) - turn (ω * Anyhow.when g) ^ l • ψ (Anyhow.when g)‖ ≤ l * δ := by
  rw [steps]
  refine (norm_sum_le_of_le _ fun j _ => (?_ : _ ≤ δ)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]
  exact (Foretold.pow_small (fun v => ((b (Anyhow.when g)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.at_small g))) j _).trans (h.at_shows g)

omit h [Fact (0 < T)] in
/-- A sum over all marks of the dial leaves only equal steps. -/
theorem pairs (hK : K ≠ 0) (w u : ℕ → V) : ∑ k : Fin K, ⟪∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l, ∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • u l⟫_ℂ = K * ∑ l ∈ Finset.range K, ⟪w l, u l⟫_ℂ := by
  have e : ∀ (k : Fin K) (l m : ℕ), ⟪conj (mark K ^ (k : ℕ)) ^ l • w l, conj (mark K ^ (k : ℕ)) ^ m • u m⟫_ℂ = (mark K ^ l * conj (mark K ^ m)) ^ (k : ℕ) * ⟪w l, u m⟫_ℂ := fun k l m => by
    rw [inner_smul_left, inner_smul_right]
    simp only [map_pow, Complex.conj_conj]
    ring
  have f : ∀ k : Fin K, ⟪∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l, ∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • u l⟫_ℂ = ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (mark K ^ l * conj (mark K ^ m)) ^ (k : ℕ) * ⟪w l, u m⟫_ℂ := fun k => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun m _ => e k l m
  rw [Finset.sum_congr rfl fun k _ => f k, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · simp only [mark_conj, one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro m hm hne
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (mark K ^ l * conj (mark K ^ m)) ^ k), around, zero_mul]
    · intro z
      exact hne ((mark_prim hK).pow_inj (Finset.mem_range.mp hm) (Finset.mem_range.mp hl) (by
        calc mark K ^ m = (mark K ^ l * conj (mark K ^ m)) * mark K ^ m := by rw [z, one_mul]
          _ = mark K ^ l * (mark K ^ m * conj (mark K ^ m)) := by ring
          _ = mark K ^ l := by rw [mark_conj, mul_one]))
    · have p : mark K ^ K = 1 := (mark_prim hK).pow_eq_one
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ K, mul_comm _ K, pow_mul, pow_mul, p]
      simp
  · exact fun h => absurd hl h

omit h [Fact (0 < T)] in
/-- The questions for the `K` marks of the dial, one after the other. -/
theorem asks (hK : K ≠ 0) (b B : V →L[ℂ] V) (v : V) : ∑ k : Fin K, ⟪ask b K (mark K ^ (k : ℕ)) v, B (ask b K (mark K ^ (k : ℕ)) v)⟫_ℂ = ∑ l ∈ Finset.range K, ⟪(b ^ l) v, B ((b ^ l) v)⟫_ℂ := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
  have sq : (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * (((√(K : ℝ))⁻¹ : ℝ) : ℂ) = ((K : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt k0.le, Complex.ofReal_inv]
  have e : ∀ k : Fin K, ⟪ask b K (mark K ^ (k : ℕ)) v, B (ask b K (mark K ^ (k : ℕ)) v)⟫_ℂ = ((K : ℝ) : ℂ)⁻¹ * ⟪∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • (b ^ l) v, ∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • B ((b ^ l) v)⟫_ℂ := fun k => by
    have a : ask b K (mark K ^ (k : ℕ)) v = (((√(K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • (b ^ l) v := by
      rw [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
      rfl
    rw [a, map_smul, map_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, sq]
    simp only [map_smul]
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, pairs hK]
  push_cast at c0 ⊢
  rw [← mul_assoc, inv_mul_cancel₀ c0, one_mul]

omit h [Fact (0 < T)] in
/-- **The questions for the moments are one measurement.** If each answer is weighted with `1 / K`, then the chances of all `K` moments add up to at most one, in every state. What is missing is the chance that the hand gives no clear answer. -/
theorem chances (hK : K ≠ 0) {b : V →L[ℂ] V} (small : ‖b‖ ≤ 1) (v : V) : ∑ k : Fin K, ‖ask b K (mark K ^ (k : ℕ)) v‖ ^ 2 ≤ K * ‖v‖ ^ 2 := by
  have a := asks hK b 1 v
  simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at a
  have c : ((∑ k : Fin K, ‖ask b K (mark K ^ (k : ℕ)) v‖ ^ 2 : ℝ) : ℂ) = ((∑ l ∈ Finset.range K, ‖(b ^ l) v‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact a
  rw [Complex.ofReal_inj.mp c]
  refine (Finset.sum_le_sum fun l _ => (?_ : _ ≤ ‖v‖ ^ 2)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  gcongr
  exact Foretold.pow_small (fun v => (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)) l v

/-- **The state without a label is the even mixture of the moments**, up to `2 c (K - 1) δ`. -/
theorem Clock.mixture (hK : K ≠ 0) {B : ℝ → V →L[ℂ] V} {c : ℝ} (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) : ‖(K : ℂ)⁻¹ * ∑ k : Fin K, given T ψ (fun t => ask (b t) K (mark K ^ (k : ℕ))) B - given T ψ 1 B‖ ≤ 2 * c * ((K - 1) * δ) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hB 0 le_rfl Fact.out)
  have δ0 := h.pos
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have m1 : ∀ k : ℕ, ‖mark K ^ k‖ = 1 := fun k => by rw [norm_pow, mark_norm, one_pow]
  have la : ∀ k : ℕ, Limited fun g : AddCircle T => ⟪ask (b (Anyhow.when g)) K (mark K ^ k) (ψ (Anyhow.when g)), B (Anyhow.when g) (ask (b (Anyhow.when g)) K (mark K ^ k) (ψ (Anyhow.when g)))⟫_ℂ := fun k => (h.ask_held (m1 k) K).inner (then_held hB (h.ask_held (m1 k) K))
  have lp : ∀ l : ℕ, Limited fun g : AddCircle T => ⟪(b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)), B (Anyhow.when g) ((b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)))⟫_ℂ := fun l => (h.pow_held l).inner (then_held hB (h.pow_held l))
  have l2 : Limited fun g : AddCircle T => ⟪ψ (Anyhow.when g), B (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ := by simpa using lp 0
  have sum : ∀ A : Finset (Fin K), overall (fun g : AddCircle T => ∑ k ∈ A, ⟪ask (b (Anyhow.when g)) K (mark K ^ (k : ℕ)) (ψ (Anyhow.when g)), B (Anyhow.when g) (ask (b (Anyhow.when g)) K (mark K ^ (k : ℕ)) (ψ (Anyhow.when g)))⟫_ℂ) = ∑ k ∈ A, given T ψ (fun t => ask (b t) K (mark K ^ (k : ℕ))) B := fun A => by
    induction A using Finset.induction_on with
    | empty => simp [overall_const]
    | insert k A hk ih =>
      simp only [Finset.sum_insert hk]
      rw [overall_add (la _) ?_, ih]
      · rfl
      · choose C hC using fun k : Fin K => la k
        exact ⟨∑ k ∈ A, C k, fun g => norm_sum_le_of_le _ fun k _ => hC k g⟩
  have l1 : Limited fun g : AddCircle T => ∑ l ∈ Finset.range K, ⟪(b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)), B (Anyhow.when g) ((b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)))⟫_ℂ := by
    choose C hC using lp
    exact ⟨∑ l ∈ Finset.range K, C l, fun g => norm_sum_le_of_le _ fun l _ => hC l g⟩
  have e : (K : ℂ)⁻¹ * ∑ k : Fin K, given T ψ (fun t => ask (b t) K (mark K ^ (k : ℕ))) B - given T ψ 1 B = overall fun g : AddCircle T => (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)), B (Anyhow.when g) ((b (Anyhow.when g) ^ l) (ψ (Anyhow.when g)))⟫_ℂ + (-1) * ⟪ψ (Anyhow.when g), B (Anyhow.when g) (ψ (Anyhow.when g))⟫_ℂ := by
    rw [← sum Finset.univ, overall_add, overall_smul _ l1, overall_smul _ l2]
    · simp only [asks hK]
      rw [given]
      simp only [Pi.one_apply, ContinuousLinearMap.one_apply]
      ring
    · obtain ⟨C, hC⟩ := l1
      exact ⟨‖(K : ℂ)⁻¹‖ * C, fun g => by rw [norm_mul]; gcongr; exact hC g⟩
    · obtain ⟨C, hC⟩ := by simpa using lp 0
      exact ⟨C, fun g => by simpa using hC g⟩
  rw [e]
  refine overall_le fun g => ?_
  set v := ψ (Anyhow.when g)
  set β := b (Anyhow.when g)
  set C := B (Anyhow.when g)
  have v1 : ‖v‖ = 1 := h.at_one g
  have each : ∀ l ∈ Finset.range K, ‖⟪(β ^ l) v, C ((β ^ l) v)⟫_ℂ - ⟪v, C v⟫_ℂ‖ ≤ 2 * c * ((K - 1) * δ) := fun l hl => by
    set w := turn (ω * Anyhow.when g) ^ l
    have w1 : ‖w‖ = 1 := by rw [norm_pow, turn_norm, one_pow]
    have d : ‖(β ^ l) v - w • v‖ ≤ (K - 1) * δ := by
      refine (h.often l g).trans ?_
      have : (l : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hl
      gcongr
      linarith
    have n : ‖(β ^ l) v‖ ≤ 1 := (Foretold.pow_small (fun v => (β.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.at_small g))) l v).trans_eq v1
    have Bn : ∀ u, ‖C u‖ ≤ c * ‖u‖ := C.le_of_opNorm_le (hB _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2)
    have q : ⟪(β ^ l) v, C ((β ^ l) v)⟫_ℂ - ⟪v, C v⟫_ℂ = ⟪(β ^ l) v - w • v, C ((β ^ l) v)⟫_ℂ + ⟪w • v, C ((β ^ l) v - w • v)⟫_ℂ := by
      have ww : conj w * w = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, w1]; simp
      have : ⟪w • v, C (w • v)⟫_ℂ = ⟪v, C v⟫_ℂ := by rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ww, one_mul]
      rw [map_sub, inner_sub_left, inner_sub_right, this]
      ring
    rw [q]
    have a1 : ‖⟪(β ^ l) v - w • v, C ((β ^ l) v)⟫_ℂ‖ ≤ (K - 1) * δ * (c * 1) := (norm_inner_le_norm _ _).trans (mul_le_mul d ((Bn _).trans (by gcongr)) (norm_nonneg _) (mul_nonneg (by linarith) δ0))
    have a2 : ‖⟪w • v, C ((β ^ l) v - w • v)⟫_ℂ‖ ≤ 1 * (c * ((K - 1) * δ)) := (norm_inner_le_norm _ _).trans (by rw [norm_smul, w1, v1, one_mul]; exact mul_le_mul_of_nonneg_left ((Bn _).trans (by gcongr)) zero_le_one)
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans_eq (by ring))
  have kc : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have f : (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(β ^ l) v, C ((β ^ l) v)⟫_ℂ + (-1) * ⟪v, C v⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, (⟪(β ^ l) v, C ((β ^ l) v)⟫_ℂ - ⟪v, C v⟫_ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc _ (K : ℂ), inv_mul_cancel₀ kc]
    ring
  rw [f, norm_mul, norm_inv, Complex.norm_natCast]
  have := norm_sum_le_of_le _ each
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  calc _ ≤ (K : ℝ)⁻¹ * (K * (2 * c * ((K - 1) * δ))) := by gcongr
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ k0.ne', one_mul]

end clock

section stretch

/-- Shift the labels by `s`. Only a small part of them jumps from the end of the stretch to its beginning. -/
theorem ends {n : ℕ} (hn : n ≠ 0) {s : ℝ} (s0 : 0 ≤ s) (hs : n * s ≤ T) : (overall fun g : AddCircle T => (if T ≤ Anyhow.when g + s then 1 else 0 : ℂ)).re ≤ 1 / n := by
  have hT : 0 < T := Fact.out
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let χ : AddCircle T → ℂ := fun g => if T ≤ Anyhow.when g + s then 1 else 0
  have hχ : ∀ g, ‖χ g‖ ≤ 1 := fun g => by simp only [χ]; split_ifs <;> simp
  have lχ : ∀ x : AddCircle T, Limited fun g => χ (g + x) := fun x => ⟨1, fun g => hχ _⟩
  have one : ∀ (g : AddCircle T) (i j : ℕ), i < j → j < n → T ≤ Anyhow.when (g + ((i * s : ℝ) : AddCircle T)) + s → T ≤ Anyhow.when (g + ((j * s : ℝ) : AddCircle T)) + s → False := fun g i j ij jn hi hj => by
    have m1 := Anyhow.when_mem (g + ((i * s : ℝ) : AddCircle T))
    have m2 := Anyhow.when_mem (g + ((j * s : ℝ) : AddCircle T))
    set x := Anyhow.when (g + ((i * s : ℝ) : AddCircle T)) with hx
    set y := Anyhow.when (g + ((j * s : ℝ) : AddCircle T)) with hy
    have z : ((y - x - (j * s - i * s) : ℝ) : AddCircle T) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub, hx, hy, Anyhow.when_coe, Anyhow.when_coe]
      abel
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff T).mp z
    rw [zsmul_eq_mul] at hm
    have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
    have jn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast jn
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have a1 : (m : ℝ) * T < 0 := by
      rw [hm]
      nlinarith [mul_nonneg s0 (sub_nonneg.mpr ij')]
    have a2 : -T < (m : ℝ) * T := by
      rw [hm]
      nlinarith [mul_nonneg s0 (sub_nonneg.mpr jn'), mul_nonneg s0 i0]
    have b1 : (m : ℝ) < 0 := by by_contra q; push_neg at q; nlinarith
    have b2 : (-1 : ℝ) < m := by by_contra q; push_neg at q; nlinarith
    have b1' : m < 0 := by exact_mod_cast b1
    have b2' : -1 < m := by exact_mod_cast b2
    omega
  have total : ∀ g, ∑ j ∈ Finset.range n, (χ (g + ((j * s : ℝ) : AddCircle T))).re ≤ 1 := fun g => by
    by_cases q : ∃ i ∈ Finset.range n, T ≤ Anyhow.when (g + ((i * s : ℝ) : AddCircle T)) + s
    · obtain ⟨i, hi, qi⟩ := q
      rw [Finset.sum_eq_single_of_mem i hi fun j hj ne => ?_]
      · simp only [χ, if_pos qi, Complex.one_re, le_refl]
      · have : ¬ T ≤ Anyhow.when (g + ((j * s : ℝ) : AddCircle T)) + s := fun qj => by
          rcases Nat.lt_or_gt_of_ne ne with l | l
          · exact one g j i l (Finset.mem_range.mp hi) qj qi
          · exact one g i j l (Finset.mem_range.mp hj) qi qj
        simp only [χ, if_neg this, Complex.zero_re]
    · push_neg at q
      rw [Finset.sum_eq_zero fun j hj => by simp only [χ, if_neg (not_le.mpr (q j hj)), Complex.zero_re]]
      norm_num
  have add : ∀ k : ℕ, (Limited fun g => ∑ j ∈ Finset.range k, χ (g + ((j * s : ℝ) : AddCircle T))) ∧ overall (fun g => ∑ j ∈ Finset.range k, χ (g + ((j * s : ℝ) : AddCircle T))) = k * overall χ := fun k => by
    induction k with
    | zero => exact ⟨⟨0, fun g => by simp⟩, by simp [overall_const]⟩
    | succ k ih =>
      refine ⟨⟨k + 1, fun g => ?_⟩, ?_⟩
      · refine (norm_sum_le_of_le _ fun j _ => hχ _).trans_eq (by simp)
      · simp only [Finset.sum_range_succ]
        rw [overall_add ih.1 (lχ _), ih.2, overall_shift ⟨1, hχ⟩]
        push_cast
        ring
  have a := Peaked.overall_dom (f := fun g => ∑ j ∈ Finset.range n, χ (g + ((j * s : ℝ) : AddCircle T))) (h := fun _ => 1) (add n).1 ⟨1, fun _ => by simp⟩ fun g => by
    beta_reduce
    have r : ∀ j : ℕ, χ (g + ((j * s : ℝ) : AddCircle T)) = (((χ (g + ((j * s : ℝ) : AddCircle T))).re : ℝ) : ℂ) := fun j => by simp only [χ]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => r j, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by simp only [χ]; split_ifs <;> simp)]
    simpa using total g
  rw [overall_const, (add n).2, Complex.one_re] at a
  have b := (Complex.re_le_norm _).trans a
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at b
  rw [le_div_iff₀ n0, mul_comm]
  exact b

/-- **Without a label nothing changes.** Let the universe have the state `ψ t` at every label `t`, and let the stretch begin a little later, by `s` with `n s ≤ T`. With a law this is the same as letting the universe move on by `s`. Then everything shows the same on average over the stretch, up to `2 c / n`. For one fixed operator, `B t` is the same for all `t`. The longer the stretch, the smaller this is. -/
theorem still {ψ : ℝ → V} (one : ∀ t, ‖ψ t‖ = 1) {B : ℝ → V →L[ℂ] V} {c : ℝ} (hB : ∀ t, ‖B t‖ ≤ c) {n : ℕ} (hn : n ≠ 0) {s : ℝ} (s0 : 0 ≤ s) (hs : n * s ≤ T) :
    ‖(given T (fun t => ψ (t + s)) 1 fun t => B (t + s)) - given T ψ 1 B‖ ≤ 2 * c / n := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hB 0)
  let f : ℝ → ℂ := fun t => ⟪ψ t, B t (ψ t)⟫_ℂ
  have hf : ∀ t, ‖f t‖ ≤ c := fun t => by
    refine (norm_inner_le_norm _ _).trans ?_
    have := (B t).le_of_opNorm_le (hB t) (ψ t)
    rw [one, mul_one] at this
    rwa [one, one_mul]
  have l1 : Limited fun g : AddCircle T => f (Anyhow.when g + s) := ⟨c, fun g => hf _⟩
  have l2 : Limited fun g : AddCircle T => f (Anyhow.when g) := ⟨c, fun g => hf _⟩
  have l3 : Limited fun g : AddCircle T => f (Anyhow.when (g + (s : AddCircle T))) := ⟨c, fun g => hf _⟩
  have a : (given T (fun t => ψ (t + s)) 1 fun t => B (t + s)) - given T ψ 1 B = overall fun g : AddCircle T => f (Anyhow.when g + s) + (-1) * f (Anyhow.when (g + (s : AddCircle T))) := by
    have sh := overall_shift l2 (s : AddCircle T)
    beta_reduce at sh
    rw [overall_add l1 ⟨c, fun g => by simpa using hf _⟩, overall_smul _ l3, sh, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have lχ : Limited fun g : AddCircle T => (if T ≤ Anyhow.when g + s then 1 else 0 : ℂ) := ⟨1, fun g => by beta_reduce; split_ifs <;> simp⟩
  rw [a]
  refine (Peaked.overall_dom (h := fun g : AddCircle T => ((2 * c : ℝ) : ℂ) * (if T ≤ Anyhow.when g + s then 1 else 0 : ℂ)) ⟨2 * c, fun g => ?_⟩ ⟨2 * c, fun g => ?_⟩ fun g => ?_).trans ?_
  · refine (norm_add_le _ _).trans ?_
    rw [neg_one_mul, norm_neg]
    linarith [hf (Anyhow.when g + s), hf (Anyhow.when (g + (s : AddCircle T)))]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    split_ifs <;> simp
  · beta_reduce
    by_cases q : T ≤ Anyhow.when g + s
    · rw [if_pos q, mul_one, Complex.ofReal_re]
      refine (norm_add_le _ _).trans ?_
      rw [neg_one_mul, norm_neg]
      linarith [hf (Anyhow.when g + s), hf (Anyhow.when (g + (s : AddCircle T)))]
    · have w : Anyhow.when (g + (s : AddCircle T)) = Anyhow.when g + s := by
        push_neg at q
        have := Anyhow.when_of (T := T) (t := Anyhow.when g + s) (add_nonneg (Anyhow.when_mem g).1 s0) q
        rwa [AddCircle.coe_add, Anyhow.when_coe] at this
      rw [if_neg q, w, mul_zero, neg_one_mul, add_neg_cancel, norm_zero, Complex.zero_re]
  · rw [overall_smul _ lχ, Complex.re_ofReal_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ends hn s0 hs) (by positivity)

/-- **What the law does.** The moment of the time `s + t`, asked for `B`, is the moment of the time `s`, asked for what `B` becomes under the law in the time `t`. Both are as in `everything`, so they differ by at most twice its error. Here `B'` is any operator that shows at each time what `B` shows after the time `t`. -/
theorem Clock.law {b : V →L[ℂ] V} {ψ : ℝ → V} {ω δ : ℝ} {K : ℕ} (h : Clock (fun _ => b) ψ T ω δ) (hK : K ≠ 0) {B B' : V →L[ℂ] V} {c s t r η : ℝ} (hB : ‖B‖ ≤ c) (hB' : ‖B'‖ ≤ c) (later : ∀ u, ⟪ψ u, B' (ψ u)⟫_ℂ = ⟪ψ (u + t), B (ψ (u + t))⟫_ℂ)
    (s0 : 0 ≤ s) (sT : s < T) (t0 : 0 ≤ s + t) (tT : s + t < T) (r0 : 0 < r) (η0 : 0 ≤ η)
    (steady : ∀ u, 0 ≤ u → u < T → ‖turn (ω * u) - turn (ω * (s + t))‖ ≤ r → ‖⟪ψ u, B (ψ u)⟫_ℂ - ⟪ψ (s + t), B (ψ (s + t))⟫_ℂ‖ ≤ η)
    (steady' : ∀ u, 0 ≤ u → u < T → ‖turn (ω * u) - turn (ω * s)‖ ≤ r → ‖⟪ψ u, B' (ψ u)⟫_ℂ - ⟪ψ s, B' (ψ s)⟫_ℂ‖ ≤ η) :
    ‖(given T ψ (fun _ => ask b K (turn (ω * (s + t)))) fun _ => B) - given T ψ (fun _ => ask b K (turn (ω * s))) fun _ => B'‖ ≤ 2 * (η + 16 * c / (K * r) + c * (2 * ((K - 1) * δ) + ((K - 1) * δ) ^ 2)) := by
  have a := h.everything (B := fun _ => B) hK (fun _ _ _ => hB) t0 tT r0 η0 steady
  have a' := h.everything (B := fun _ => B') hK (fun _ _ _ => hB') s0 sT r0 η0 steady'
  rw [later s, norm_sub_rev] at a'
  have := (norm_sub_le_norm_sub_add_norm_sub (given T ψ (fun _ => ask b K (turn (ω * (s + t)))) fun _ => B) ⟪ψ (s + t), B (ψ (s + t))⟫_ℂ (given T ψ (fun _ => ask b K (turn (ω * s))) fun _ => B')).trans (add_le_add a a')
  linarith

omit [Fact (0 < T)] in
/-- **Where nothing happens there is no clock.** If the states at two labels are the same up to a phase, then one hand cannot point in two opposite directions, unless its error is at least one. So an empty universe has no clock with an error below one. In `Realclocks` it has one, because there the hand may be another operator at each label. -/
theorem none {b : V →L[ℂ] V} {v u : V} {p z : ℂ} {δ : ℝ} (one : ‖v‖ = 1) (same : u = p • v) (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) (h1 : ‖b v - z • v‖ ≤ δ) (h2 : ‖b u - (-z) • u‖ ≤ δ) : 1 ≤ δ := by
  have e : b u - (-z) • u = p • (b v - (-z) • v) := by rw [same, map_smul, smul_sub, smul_comm]
  rw [e, norm_smul, hp, one_mul] at h2
  have d : (2 * z) • v = (b v - (-z) • v) - (b v - z • v) := by module
  have n : ‖(2 * z) • v‖ = 2 := by rw [norm_smul, norm_mul, hz, one]; norm_num
  have := norm_sub_le (b v - (-z) • v) (b v - z • v)
  rw [← d, n] at this
  linarith

end stretch

section all
variable {ι : Type*} [Fintype ι] [Nonempty ι] {ψ : ℝ → V} {ω δ : ℝ} {K : ℕ}

omit [Fact (0 < T)] in
/-- The average hand of many clocks is as good as each of them. -/
theorem crowd {b : ι → ℝ → V →L[ℂ] V} (h : ∀ i, Clock (b i) ψ T ω δ) : Clock (fun t => mean fun i => b i t) ψ T ω δ where
  one := (h (Classical.arbitrary ι)).one
  small t t0 tT := mean_le _ fun i => (h i).small t t0 tT
  shows t t0 tT := by
    have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have e : (mean fun i => b i t) (ψ t) - turn (ω * t) • ψ t = ((Fintype.card ι : ℂ))⁻¹ • ∑ i, (b i t (ψ t) - turn (ω * t) • ψ t) := by
      rw [mean_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul (Fintype.card ι : ℂ)⁻¹, inv_mul_cancel₀ (by exact_mod_cast n0.ne'), one_smul]
    rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ n0]
    refine (norm_sum_le_of_le _ fun i _ => (h i).shows t t0 tT).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  runs := (h (Classical.arbitrary ι)).runs
  round := (h (Classical.arbitrary ι)).round

/-- The parts of `time` and of `anywhere` that they have in common. -/
theorem parts {b : ι → ℝ → V →L[ℂ] V} (h : ∀ i, Clock (b i) ψ T ω δ) (hK : K ≠ 0) (fits : (K - 1) * δ ≤ 1) :
    (∀ (B : ℝ → V →L[ℂ] V) (c : ℝ), (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) → ‖(K : ℂ)⁻¹ * ∑ k : Fin K, given T ψ (fun t => ask (mean fun i => b i t) K (turn (2 * Real.pi * (k : ℕ) / K))) B - given T ψ 1 B‖ ≤ 2 * c * ((K - 1) * δ)) ∧
    (∀ θ, ‖given T ψ (fun t => ask (mean fun i => b i t) K (turn θ)) 1 - 1‖ ≤ 3 * ((K - 1) * δ)) ∧
    (∀ i θ, (overall fun g : AddCircle T => ((‖b i (Anyhow.when g) (ask (mean fun i => b i (Anyhow.when g)) K (turn θ) (ψ (Anyhow.when g))) - turn θ • ask (mean fun i => b i (Anyhow.when g)) K (turn θ) (ψ (Anyhow.when g))‖ ^ 2 : ℝ) : ℂ)).re ≤ ((2 * K - 1) * δ + 2 / √K) ^ 2) ∧
    ∀ (B : ℝ → V →L[ℂ] V) (c s r η : ℝ), (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) → 0 ≤ s → s < T → 0 < r → 0 ≤ η →
      (∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪ψ t, B t (ψ t)⟫_ℂ - ⟪ψ s, B s (ψ s)⟫_ℂ‖ ≤ η) →
      ‖given T ψ (fun t => ask (mean fun i => b i t) K (turn (ω * s))) B - ⟪ψ s, B s (ψ s)⟫_ℂ‖ ≤ η + 16 * c / (K * r) + 3 * c * ((K - 1) * δ) := by
  have m := crowd h
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have ε0 : 0 ≤ (K - 1) * δ := mul_nonneg (by linarith) m.pos
  have ε2 : ((K - 1) * δ) ^ 2 ≤ (K - 1) * δ := by nlinarith
  refine ⟨fun B c hB => ?_, fun θ => (m.equal hK (turn_norm θ)).trans (by linarith), fun i θ => (m.others (h i) hK (turn_norm θ)).trans_eq (by ring), fun B c s r η hB s0 sT r0 η0 steady => (m.everything hK hB s0 sT r0 η0 steady).trans ?_⟩
  · have := m.mixture hK hB
    simpa only [mark_turn] using this
  · have c0 : 0 ≤ c := (norm_nonneg _).trans (hB 0 le_rfl Fact.out)
    have := mul_le_mul_of_nonneg_left ε2 c0
    linarith

/-- **Clocks inside a universe make its time.** `ψ t` is the state of the universe at the label `t`, in any way. Each clock `i` has one hand `b i`, a fixed operator. Between `0` and `T` it shows the label up to `δ`. That is all that is asked. Leave the label out: then all that remains is the average over the stretch, `given T ψ 1`. Let `K` be a number of moments with `(K - 1) δ ≤ 1`. The question for the moment `z` is made from the hands and from nothing else, `ask (mean b) K z`. Then:

* Nothing changes any more: if the universe moves on by `s`, where `n s ≤ T`, every average stays the same up to `2 c / n`.
* The average is the even mixture of the `K` moments, up to `2 c (K - 1) δ`.
* All moments weigh the same, up to `3 (K - 1) δ`.
* In every moment every clock shows this moment, up to `(2 K - 1) δ + 2 / √K` in the root mean square.
* In every moment everything shows what it showed at that time. Let `B` be any operator of size at most `c`, and let its average change by at most `η` while the hands should turn by at most `r`. Then in the moment of the time `s` its average is the one at the time `s`, up to `η + 16 c / (K r) + 3 c (K - 1) δ`. -/
theorem time {b : ι → V →L[ℂ] V} (h : ∀ i, Clock (fun _ => b i) ψ T ω δ) (one : ∀ t, ‖ψ t‖ = 1) (hK : K ≠ 0) (fits : (K - 1) * δ ≤ 1) :
    (∀ (B : V →L[ℂ] V) (c s : ℝ) (n : ℕ), ‖B‖ ≤ c → n ≠ 0 → 0 ≤ s → n * s ≤ T → ‖(given T (fun t => ψ (t + s)) 1 fun _ => B) - given T ψ 1 fun _ => B‖ ≤ 2 * c / n) ∧
    (∀ (B : V →L[ℂ] V) (c : ℝ), ‖B‖ ≤ c → ‖((K : ℂ)⁻¹ * ∑ k : Fin K, given T ψ (fun _ => ask (mean b) K (turn (2 * Real.pi * (k : ℕ) / K))) fun _ => B) - given T ψ 1 fun _ => B‖ ≤ 2 * c * ((K - 1) * δ)) ∧
    (∀ θ, ‖given T ψ (fun _ => ask (mean b) K (turn θ)) 1 - 1‖ ≤ 3 * ((K - 1) * δ)) ∧
    (∀ i θ, (overall fun g : AddCircle T => ((‖b i (ask (mean b) K (turn θ) (ψ (Anyhow.when g))) - turn θ • ask (mean b) K (turn θ) (ψ (Anyhow.when g))‖ ^ 2 : ℝ) : ℂ)).re ≤ ((2 * K - 1) * δ + 2 / √K) ^ 2) ∧
    ∀ (B : V →L[ℂ] V) (c s r η : ℝ), ‖B‖ ≤ c → 0 ≤ s → s < T → 0 < r → 0 ≤ η →
      (∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪ψ t, B (ψ t)⟫_ℂ - ⟪ψ s, B (ψ s)⟫_ℂ‖ ≤ η) →
      ‖(given T ψ (fun _ => ask (mean b) K (turn (ω * s))) fun _ => B) - ⟪ψ s, B (ψ s)⟫_ℂ‖ ≤ η + 16 * c / (K * r) + 3 * c * ((K - 1) * δ) := by
  obtain ⟨p1, p2, p3, p4⟩ := parts h hK fits
  exact ⟨fun B c s n hB hn s0 hs => still one (fun _ => hB) hn s0 hs, fun B c hB => p1 _ c fun _ _ _ => hB, p2, p3, fun B c s r η hB s0 sT r0 η0 steady => p4 _ c s r η (fun _ _ _ => hB) s0 sT r0 η0 steady⟩

omit [Fact (0 < T)] [Fintype ι] [Nonempty ι] in
/-- The same with a law: the state at the label `t` is `U t Φ`, and the clocks are those of `Realclocks.lawful`. -/
theorem lawful {b : ι → V →L[ℂ] V} {U : ℝ → V ≃ₗᵢ[ℂ] V} {Φ : V} (one : ‖Φ‖ = 1) (small : ∀ i, ‖b i‖ ≤ 1) (shows : ∀ t, 0 ≤ t → t < T → ∀ i, ‖b i (U t Φ) - turn (ω * t) • U t Φ‖ ≤ δ) (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (i : ι) : Clock (fun _ => b i) (fun t => U t Φ) T ω δ where
  one _ _ _ := (LinearIsometryEquiv.norm_map _ _).trans one
  small _ _ _ := small i
  shows t t0 tT := shows t t0 tT i
  runs := runs
  round := round

/-- The question for the moment `z`, asked of the thing `β`. -/
noncomputable def query {A : Type*} [Ring A] [Algebra ℂ A] (β : A) (K : ℕ) (z : ℂ) : A := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • β ^ l

omit [Fact (0 < T)] [Nonempty ι] in
theorem query_ask {A : Type*} [Ring A] [Algebra ℂ A] (π : A →ₐ[ℂ] (V →L[ℂ] V)) (β : ι → A) (K : ℕ) (z : ℂ) : π (query ((Fintype.card ι : ℂ)⁻¹ • ∑ i, β i) K z) = ask (mean fun i => π (β i)) K z := by
  simp only [query, ask, mean, map_smul, map_sum, map_pow]

/-- **The same in any spacetime.** In a curved spacetime there may be no law that takes the state from one slice to the next. But things stay the same things. Let `A` be the algebra of the things in the universe, with sums and products. On the slice with the label `t` the thing `X` is the operator `π t X`, where `π t` respects sums and products, and the state is `ψ t`, which may be the same for all `t`. Each clock has one hand `β i`, one thing. On each slice it shows the label up to `δ`. Then the moments are made by the questions `query β K z`, one thing for each moment, and everything in `time` holds. -/
theorem anywhere {A : Type*} [Ring A] [Algebra ℂ A] (π : ℝ → A →ₐ[ℂ] (V →L[ℂ] V)) {β : ι → A} (h : ∀ i, Clock (fun t => π t (β i)) ψ T ω δ) (hK : K ≠ 0) (fits : (K - 1) * δ ≤ 1) :
    let hand := (Fintype.card ι : ℂ)⁻¹ • ∑ i, β i
    (∀ (X : A) (c s : ℝ) (n : ℕ), (∀ t, ‖ψ t‖ = 1) → (∀ t, ‖π t X‖ ≤ c) → n ≠ 0 → 0 ≤ s → n * s ≤ T → ‖(given T (fun t => ψ (t + s)) 1 fun t => π (t + s) X) - given T ψ 1 fun t => π t X‖ ≤ 2 * c / n) ∧
    (∀ (X : A) (c : ℝ), (∀ t, 0 ≤ t → t < T → ‖π t X‖ ≤ c) → ‖((K : ℂ)⁻¹ * ∑ k : Fin K, given T ψ (fun t => π t (query hand K (turn (2 * Real.pi * (k : ℕ) / K)))) fun t => π t X) - given T ψ 1 fun t => π t X‖ ≤ 2 * c * ((K - 1) * δ)) ∧
    (∀ θ, ‖given T ψ (fun t => π t (query hand K (turn θ))) 1 - 1‖ ≤ 3 * ((K - 1) * δ)) ∧
    (∀ i θ, (overall fun g : AddCircle T => ((‖π (Anyhow.when g) (β i) (π (Anyhow.when g) (query hand K (turn θ)) (ψ (Anyhow.when g))) - turn θ • π (Anyhow.when g) (query hand K (turn θ)) (ψ (Anyhow.when g))‖ ^ 2 : ℝ) : ℂ)).re ≤ ((2 * K - 1) * δ + 2 / √K) ^ 2) ∧
    ∀ (X : A) (c s r η : ℝ), (∀ t, 0 ≤ t → t < T → ‖π t X‖ ≤ c) → 0 ≤ s → s < T → 0 < r → 0 ≤ η →
      (∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪ψ t, π t X (ψ t)⟫_ℂ - ⟪ψ s, π s X (ψ s)⟫_ℂ‖ ≤ η) →
      ‖(given T ψ (fun t => π t (query hand K (turn (ω * s)))) fun t => π t X) - ⟪ψ s, π s X (ψ s)⟫_ℂ‖ ≤ η + 16 * c / (K * r) + 3 * c * ((K - 1) * δ) := by
  obtain ⟨p1, p2, p3, p4⟩ := parts h hK fits
  simp only [query_ask]
  exact ⟨fun X c s n one hX hn s0 hs => still one hX hn s0 hs, fun X c hX => p1 _ c hX, p2, p3, fun X c s r η hX => p4 _ c s r η hX⟩

end all

#print axioms aim_norm
#print axioms unit
#print axioms Clock.pos
#print axioms Clock.at_one
#print axioms Clock.at_small
#print axioms Clock.at_shows
#print axioms Clock.peak_held
#print axioms Clock.peak_norm
#print axioms Clock.asked_held
#print axioms ask_small
#print axioms Clock.ask_held
#print axioms Clock.pow_held
#print axioms then_held
#print axioms steps
#print axioms ask_sub
#print axioms Clock.close
#print axioms Clock.weighted
#print axioms Clock.equal
#print axioms Clock.everything
#print axioms Clock.others
#print axioms Clock.often
#print axioms pairs
#print axioms asks
#print axioms chances
#print axioms Clock.mixture
#print axioms ends
#print axioms still
#print axioms Clock.law
#print axioms none
#print axioms crowd
#print axioms parts
#print axioms time
#print axioms lawful
#print axioms query_ask
#print axioms anywhere
end Within
