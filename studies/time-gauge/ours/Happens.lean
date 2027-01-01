import Unfolds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **What happens in a history can be read from the state that never changes.** `Unfolds` makes a history from an unchanging state and its clocks. This page says what it is a history of. The chance of any thing at any time is a sum over the connections of this thing with the steps of the hand in the unchanging state. So a thing changes in the history exactly if it is connected with the hand. If nothing is, only the hands move. -/
namespace Happens
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- How the thing `B` is connected in the state `Φ` with `m - l` steps of the hand `b`. If the hand and the thing have nothing to do with each other, this is zero, except for no step at all, where it is what `B` shows. -/
noncomputable def tie (b B : V →L[ℂ] V) (Φ : V) (l m : ℕ) : ℂ := if l ≤ m then ⟪Φ, B ((b ^ (m - l)) Φ)⟫_ℂ else ⟪(b ^ (l - m)) Φ, B Φ⟫_ℂ

/-- What the unchanging state says about `B` at the time at which the hand shows `z`. -/
noncomputable def course (b B : V →L[ℂ] V) (Φ : V) (K : ℕ) (z : ℂ) : ℂ := (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * tie b B Φ l m

variable {b B : V →L[ℂ] V} {Φ : V} {K : ℕ} {ε : ℝ} {z : ℂ}

/-- `Unfolds.keeps` for a state of any length: an operator that hardly shortens one state keeps its comparison with all others. -/
theorem holds {C : V →L[ℂ] V} (small : ∀ v, ‖C v‖ ≤ ‖v‖) {v : V} {ε : ℝ} (ε0 : 0 ≤ ε) (h : ‖v‖ ^ 2 - ε ^ 2 ≤ ‖C v‖ ^ 2) (x : V) : ‖⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ‖ ≤ ε * ‖x‖ := by
  set q : ℂ := ⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ with hq
  rcases eq_or_ne q 0 with z | z
  · rw [z, norm_zero]; positivity
  have n0 : 0 < ‖q‖ := norm_pos_iff.mpr z
  have d := discrim_le_zero (a := ‖q‖ ^ 2 * ε ^ 2) (b := -(2 * ‖q‖ ^ 2)) (c := ‖x‖ ^ 2) fun s => by
    have s1 := pow_le_pow_left₀ (norm_nonneg _) (small (((s : ℂ) * q) • v + x)) 2
    rw [map_add, map_smul, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_left, norm_smul, norm_smul, norm_mul, Complex.norm_real] at s1
    have e : RCLike.re (conj ((s : ℂ) * q) * ⟪C v, C x⟫_ℂ) - RCLike.re (conj ((s : ℂ) * q) * ⟪v, x⟫_ℂ) = s * ‖q‖ ^ 2 := by
      have t : conj ((s : ℂ) * q) * ⟪C v, C x⟫_ℂ - conj ((s : ℂ) * q) * ⟪v, x⟫_ℂ = ((s * ‖q‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_sub, ← hq, map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj q), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      rw [← map_sub, t]
      exact Complex.ofReal_re _
    have a : ‖s‖ ^ 2 = s * s := by rw [Real.norm_eq_abs, sq_abs, sq]
    have b1 : (‖s‖ * ‖q‖ * ‖v‖) ^ 2 = s * s * ‖q‖ ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, mul_pow, a]
    have b2 : (‖s‖ * ‖q‖ * ‖C v‖) ^ 2 = s * s * ‖q‖ ^ 2 * ‖C v‖ ^ 2 := by rw [mul_pow, mul_pow, a]
    rw [b1, b2] at s1
    have m := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_self_nonneg s) (sq_nonneg ‖q‖))
    have c0 := sq_nonneg ‖C x‖
    nlinarith
  rw [discrim] at d
  have : ‖q‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
    have p := pow_pos n0 2
    by_contra hh
    push_neg at hh
    nlinarith [mul_pos p (sub_pos.mpr hh)]
  exact le_of_sq_le_sq this (by positivity)

/-- Moving the same number of steps on both sides changes hardly anything. -/
theorem tied (small : ∀ v, ‖b v‖ ≤ ‖v‖) (one : ‖Φ‖ = 1) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(b ^ (K - 1)) Φ‖ ^ 2) (apart : B * b = b * B) {l m : ℕ} (hl : l < K) (hm : m < K) : ‖⟪(b ^ l) Φ, B ((b ^ m) Φ)⟫_ℂ - tie b B Φ l m‖ ≤ ε * ‖B‖ := by
  have com : ∀ (n : ℕ) (v : V), B ((b ^ n) v) = (b ^ n) (B v) := fun n v => by
    rw [← ContinuousLinearMap.mul_apply, ((show Commute B b from apart).pow_right n).eq, ContinuousLinearMap.mul_apply]
  have pw : ∀ (n : ℕ) (v : V), ‖(b ^ n) v‖ ≤ ‖v‖ := fun n v => Foretold.pow_small small n v
  have up : ∀ n < K, 1 - ε ^ 2 ≤ ‖(b ^ n) Φ‖ ^ 2 := fun n hn => by
    refine high.trans ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ K - 1 by omega)
    rw [hd, add_comm, pow_add, ContinuousLinearMap.mul_apply]
    gcongr
    exact pw d _
  have fine : ∀ v, ‖v‖ ≤ 1 → ‖B v‖ ≤ ‖B‖ := fun v hv => (B.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have step : ∀ (n d : ℕ), n + d < K → ‖(b ^ d) Φ‖ ^ 2 - ε ^ 2 ≤ ‖(b ^ n) ((b ^ d) Φ)‖ ^ 2 := fun n d nd => by
    have h1 := up (n + d) nd
    rw [pow_add, ContinuousLinearMap.mul_apply] at h1
    have h2 : ‖(b ^ d) Φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((pw d Φ).trans_eq one)
    linarith
  rw [tie]
  split_ifs with lm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lm
    rw [Nat.add_sub_cancel_left, pow_add, ContinuousLinearMap.mul_apply, com l]
    refine (holds (pw l) e0 (by simpa using step l 0 (by omega)) _).trans ?_
    gcongr
    exact fine _ ((pw d Φ).trans_eq one)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ l by omega)
    rw [Nat.add_sub_cancel_left, com m, pow_add, ContinuousLinearMap.mul_apply]
    refine (holds (pw m) e0 (step m d hl) _).trans ?_
    gcongr
    exact fine _ one.le

/-- **What happens at a time can be read from the unchanging state.** Ask one clock for the time `z`. What `B` shows then is `course`, a sum over the connections of `B` with the steps of the hand in the state `Φ` that never changes. For a hand that always shows something (`ε = 0`) this is exact. `B` is anything that leaves this clock alone. -/
theorem happens (small : ∀ v, ‖b v‖ ≤ ‖v‖) (one : ‖Φ‖ = 1) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(b ^ (K - 1)) Φ‖ ^ 2) (apart : B * b = b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) :
    ‖⟪ask b K z Φ, B (ask b K z Φ)⟫_ℂ - course b B Φ K z‖ ≤ K * ε * ‖B‖ := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have sq : (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * (((√(K : ℝ))⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt k0.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  have e : ⟪ask b K z Φ, B (ask b K z Φ)⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * ⟪(b ^ l) Φ, B ((b ^ m) Φ)⟫_ℂ := by
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner, inner_sum, Complex.conj_ofReal, map_pow, Complex.conj_conj]
    have c : ∀ m : ℕ, conj z ^ m * ((((√(K : ℝ))⁻¹ : ℝ) : ℂ) * ∑ l ∈ Finset.range K, z ^ l * ⟪(b ^ l) Φ, B ((b ^ m) Φ)⟫_ℂ) = (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * ∑ l ∈ Finset.range K, z ^ l * conj z ^ m * ⟪(b ^ l) Φ, B ((b ^ m) Φ)⟫_ℂ := fun m => by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    simp only [c]
    rw [← Finset.mul_sum, ← mul_assoc, sq, Finset.sum_comm]
  rw [e, course, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ k0]
  refine (norm_sum_le_of_le _ fun l hl => (?_ : _ ≤ K * (ε * ‖B‖))).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun m hm => (?_ : _ ≤ ε * ‖B‖)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hz, one_pow, one_pow, one_mul, one_mul]
  exact tied small one e0 high apart (Finset.mem_range.mp hl) (Finset.mem_range.mp hm)

/-- **If a thing is not connected with the hand, nothing happens to it.** Then it shows at every time what it shows in the unchanging state. -/
theorem idle (free : ∀ d, 0 < d → d < K → ⟪Φ, B ((b ^ d) Φ)⟫_ℂ = 0 ∧ ⟪(b ^ d) Φ, B Φ⟫_ℂ = 0) (hK : K ≠ 0) (hz : ‖z‖ = 1) : course b B Φ K z = ⟪Φ, B Φ⟫_ℂ := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have inner : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * tie b B Φ l m = ⟪Φ, B Φ⟫_ℂ := fun l hl => by
    rw [Finset.sum_eq_single_of_mem l hl fun m hm ml => ?_]
    · rw [← mul_pow, zz, one_pow, one_mul, tie, if_pos le_rfl, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
    · have hl' := Finset.mem_range.mp hl
      have hm' := Finset.mem_range.mp hm
      rw [tie]
      split_ifs with lm
      · rw [(free (m - l) (by omega) (by omega)).1, mul_zero]
      · rw [(free (l - m) (by omega) (by omega)).2, mul_zero]
  rw [course, Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ k0]

/-- **The connections can be read from the history.** Take `2 K` times that are spread evenly over the dial. What `B` shows at these times gives back its connection with each number `d` of steps of the hand. -/
theorem reads (hK : K ≠ 0) {d : ℕ} (dK : d < K) : (2 * K : ℂ)⁻¹ * ∑ k ∈ Finset.range (2 * K), (mark (2 * K) ^ k) ^ d * course b B Φ K (mark (2 * K) ^ k) = ((K - d : ℕ) : ℂ) / K * ⟪Φ, B ((b ^ d) Φ)⟫_ℂ := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have n0 : 2 * K ≠ 0 := by omega
  set w := mark (2 * K) with hw
  have ww : ∀ k : ℕ, w ^ k * conj (w ^ k) = 1 := fun k => mark_conj _ _
  have one : ∀ l m : ℕ, l < K → m < K → ∑ k ∈ Finset.range (2 * K), (w ^ k) ^ d * ((w ^ k) ^ l * conj (w ^ k) ^ m) = if m = l + d then (2 * K : ℂ) else 0 := fun l m hl hm => by
    split_ifs with e
    · subst e
      rw [Finset.sum_congr rfl fun k _ => show (w ^ k) ^ d * ((w ^ k) ^ l * conj (w ^ k) ^ (l + d)) = 1 by
        rw [← mul_assoc, ← pow_add, add_comm d, ← mul_pow, ww, one_pow]]
      simp
    · by_cases lm : m ≤ l + d
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le lm
        rw [Finset.sum_congr rfl fun k _ => show (w ^ k) ^ d * ((w ^ k) ^ l * conj (w ^ k) ^ m) = (w ^ c) ^ k by
          rw [← mul_assoc, ← pow_add, add_comm d, hc, pow_add, mul_right_comm, ← mul_pow, ww, one_pow, one_mul, ← pow_mul, ← pow_mul, mul_comm]]
        refine around (fun h => ?_) (by rw [← pow_mul, mul_comm, pow_mul, (mark_prim n0).pow_eq_one, one_pow])
        have := Nat.le_of_dvd (by omega) ((mark_prim n0).dvd_of_pow_eq_one c h)
        omega
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show l + d ≤ m by omega)
        have cw : ∀ k : ℕ, conj (w ^ k) = conj w ^ k := fun k => map_pow _ _ _
        rw [Finset.sum_congr rfl fun k _ => show (w ^ k) ^ d * ((w ^ k) ^ l * conj (w ^ k) ^ m) = (conj w ^ c) ^ k by
          rw [← mul_assoc, ← pow_add, add_comm d, hc, pow_add (conj (w ^ k)), ← mul_assoc, ← mul_pow, ww, one_pow, one_mul, cw, ← pow_mul, ← pow_mul, mul_comm]]
        have cp : conj w ^ (2 * K) = 1 := by rw [← map_pow, (mark_prim n0).pow_eq_one, map_one]
        refine around (fun h => ?_) (by rw [← pow_mul, mul_comm, pow_mul, cp, one_pow])
        have h' : w ^ c = 1 := by
          have := congrArg conj h
          rwa [map_pow, Complex.conj_conj, map_one] at this
        have := Nat.le_of_dvd (by omega) ((mark_prim n0).dvd_of_pow_eq_one c h')
        omega
  have sum : ∑ k ∈ Finset.range (2 * K), (w ^ k) ^ d * course b B Φ K (w ^ k) = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (if m = l + d then (2 * K : ℂ) else 0) * tie b B Φ l m := by
    have : ∀ k ∈ Finset.range (2 * K), (w ^ k) ^ d * course b B Φ K (w ^ k) = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (w ^ k) ^ d * ((w ^ k) ^ l * conj (w ^ k) ^ m) * tie b B Φ l m := fun k _ => by
      rw [course, mul_left_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_mul, one l m (Finset.mem_range.mp hl) (Finset.mem_range.mp hm)]
  have row : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (if m = l + d then (2 * K : ℂ) else 0) * tie b B Φ l m = if l < K - d then (2 * K : ℂ) * ⟪Φ, B ((b ^ d) Φ)⟫_ℂ else 0 := fun l _ => by
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem (l + d) (Finset.mem_range.mpr (by omega)) fun m _ ne => by rw [if_neg ne, zero_mul], if_pos rfl, tie, if_pos (by omega), Nat.add_sub_cancel_left]
    · exact Finset.sum_eq_zero fun m hm => by
        have := Finset.mem_range.mp hm
        rw [if_neg (by omega), zero_mul]
  rw [sum, Finset.sum_congr rfl row, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have card : (Finset.filter (fun l => l < K - d) (Finset.range K)).card = K - d := by
    rw [show Finset.filter (fun l => l < K - d) (Finset.range K) = Finset.range (K - d) by ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  rw [card]
  field_simp

/-- **A thing that shows the same at all times has no connection with the hand.** Together with `idle`: a thing changes in the history exactly if it is connected with the hand in the unchanging state. -/
theorem silent (hK : K ≠ 0) {c : ℂ} (same : ∀ z : ℂ, ‖z‖ = 1 → course b B Φ K z = c) {d : ℕ} (d0 : 0 < d) (dK : d < K) : ⟪Φ, B ((b ^ d) Φ)⟫_ℂ = 0 := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have n0 : 2 * K ≠ 0 := by omega
  have r := reads (b := b) (B := B) (Φ := Φ) hK dK
  have z : ∑ k ∈ Finset.range (2 * K), (mark (2 * K) ^ k) ^ d * course b B Φ K (mark (2 * K) ^ k) = 0 := by
    rw [Finset.sum_congr rfl fun k _ => show _ = (mark (2 * K) ^ d) ^ k * c by
      rw [same _ (by rw [norm_pow, mark_norm, one_pow]), ← pow_mul, ← pow_mul, mul_comm k], ← Finset.sum_mul, around, zero_mul]
    · intro h
      have := Nat.le_of_dvd d0 ((mark_prim n0).dvd_of_pow_eq_one d h)
      omega
    · rw [← pow_mul, mul_comm d, pow_mul, (mark_prim n0).pow_eq_one, one_pow]
  rw [z, mul_zero] at r
  rcases mul_eq_zero.mp r.symm with h | h
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact absurd h (by exact_mod_cast (show K - d ≠ 0 by omega))
    · exact absurd h k0
  · exact h

section crowd
variable {ι : Type*} [Fintype ι] [Nonempty ι] {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} {ω δ : ℝ}

/-- **What happens in the history of `Unfolds.Crowd.history`.** The state `told b Φ K ω t` is the one at the time `t`. What `B` shows in it is the sum `course` over its connections with the steps of one of the hands in the unchanging state, up to an error that is computed. `B` is anything that leaves this one clock alone. With `idle` and `silent`: only what is connected with the hands changes. -/
theorem told_course (h : Crowd U b Φ K ω δ ε) (hK : K ≠ 0) (fits : (K - 1) * δ + ε ≤ 1 / 2) {j : ι} (apart : B * b j = b j * B) (t : ℝ) :
    ‖⟪told b Φ K ω t, B (told b Φ K ω t)⟫_ℂ - course (b j) B Φ K (turn (ω * t))‖ ≤ ((K - 1) * δ + ε + (5 / 2 + √K * ((K - 1) * δ / 2)) * (√K * ((K - 1) * δ / 2)) + K * ε) * ‖B‖ := by
  have z1 : ‖turn (ω * t)‖ = 1 := turn_norm _
  set z := turn (ω * t) with hz
  set x := ask (mean b) K z Φ with hx
  set y := ask (b j) K z Φ with hy
  set D := √K * ((K - 1) * δ / 2) with hD
  have w := abs_le.mp (h.weight hK)
  have al : ‖x‖ = ‖ask (mean b) K 1 Φ‖ := h.alike t
  have d : ‖x - y‖ ≤ D := either h.mean_small (h.small j) (h.mean_com j) (h.near j) hK z1
  have D0 : 0 ≤ D := (norm_nonneg _).trans d
  rw [← al] at w
  have N2 : 1 / 2 ≤ ‖x‖ ^ 2 := by linarith [w.1]
  have N0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with e | e
    · rw [← e] at N2; norm_num at N2
    · exact e
  have Nle : ‖x‖ ≤ 5 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith [w.2]
  have yle : ‖y‖ ≤ ‖x‖ + D := by
    have : y = x - (x - y) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have e1 : ⟪told b Φ K ω t, B (told b Φ K ω t)⟫_ℂ - ⟪x, B x⟫_ℂ = (((‖x‖ ^ 2)⁻¹ - 1 : ℝ) : ℂ) * ⟪x, B x⟫_ℂ := by
    rw [told, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← al]
    push_cast
    ring
  have b1 : ‖⟪told b Φ K ω t, B (told b Φ K ω t)⟫_ℂ - ⟪x, B x⟫_ℂ‖ ≤ ((K - 1) * δ + ε) * ‖B‖ := by
    have i : ‖⟪x, B x⟫_ℂ‖ ≤ ‖x‖ ^ 2 * ‖B‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [B.le_opNorm x, norm_nonneg x]
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left i (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e : |(‖x‖ ^ 2)⁻¹ - 1| * ‖x‖ ^ 2 = |‖x‖ ^ 2 - 1| := by
      rw [← abs_of_pos (show 0 < ‖x‖ ^ 2 by positivity), ← abs_mul, abs_of_pos (show 0 < ‖x‖ ^ 2 by positivity), sub_mul, inv_mul_cancel₀ (by positivity), one_mul, abs_sub_comm]
    rw [e]
    exact abs_le.mpr w
  have b2 : ‖⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ‖ ≤ (5 / 2 + D) * D * ‖B‖ := by
    have e : ⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ = ⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ := by rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [e]
    have i1 : ‖⟪x - y, B x⟫_ℂ‖ ≤ D * (‖B‖ * (5 / 4)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact (B.le_opNorm x).trans (by gcongr)
    have i2 : ‖⟪y, B (x - y)⟫_ℂ‖ ≤ (5 / 4 + D) * (‖B‖ * D) := by
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      · linarith
      · exact (B.le_opNorm _).trans (by gcongr)
    refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans_eq ?_)
    ring
  have b3 := happens (b := b j) (B := B) (h.each_le j 1 |> fun e v => by simpa using e v) h.one h.pos (h.clear j) apart hK z1
  have e : ⟪told b Φ K ω t, B (told b Φ K ω t)⟫_ℂ - course (b j) B Φ K z = (⟪told b Φ K ω t, B (told b Φ K ω t)⟫_ℂ - ⟪x, B x⟫_ℂ) + (⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ) + (⟪y, B y⟫_ℂ - course (b j) B Φ K z) := by ring
  rw [e]
  refine (norm_add₃_le).trans ((add_le_add_three b1 b2 b3).trans_eq ?_)
  ring

end crowd

/-- **Where nothing happens there is no clock, in any spacetime.** This belongs to `Within.anywhere`. Let `A` be the algebra of the things in the universe, and let `π` and `π'` say which operators stand for them on two slices. If every thing shows the same on both slices, no hand points in opposite directions on them, unless its error is at least one. So the moments in `anywhere` come from things that show something else on other slices. -/
theorem quiet [CompleteSpace V] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (π π' : A →⋆ₐ[ℂ] (V →L[ℂ] V)) {ψ ψ' : V} (one : ‖ψ'‖ = 1) (same : ∀ X : A, ⟪ψ, π X ψ⟫_ℂ = ⟪ψ', π' X ψ'⟫_ℂ) {β : A} {δ : ℝ} (hz : ‖z‖ = 1) (h1 : ‖π β ψ - z • ψ‖ ≤ δ) (h2 : ‖π' β ψ' - (-z) • ψ'‖ ≤ δ) : 1 ≤ δ := by
  have sq : ∀ (ρ : A →⋆ₐ[ℂ] (V →L[ℂ] V)) (v : V), ((‖ρ β v - z • v‖ ^ 2 : ℝ) : ℂ) = ⟪v, ρ (star (β - z • 1) * (β - z • 1)) v⟫_ℂ := fun ρ v => by
    have e : ρ (β - z • 1) v = ρ β v - z • v := by
      rw [map_sub, map_smul, map_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rw [map_mul, map_star, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint, adjoint_inner_right, e, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e : ‖π' β ψ' - z • ψ'‖ ≤ δ := by
    have : ((‖π β ψ - z • ψ‖ ^ 2 : ℝ) : ℂ) = ((‖π' β ψ' - z • ψ'‖ ^ 2 : ℝ) : ℂ) := by rw [sq, sq, same]
    have s := Complex.ofReal_inj.mp this
    rwa [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp s]
  have d : (2 * z) • ψ' = (π' β ψ' - (-z) • ψ') - (π' β ψ' - z • ψ') := by module
  have n : ‖(2 * z) • ψ'‖ = 2 := by rw [norm_smul, norm_mul, hz, one]; norm_num
  have := norm_sub_le (π' β ψ' - (-z) • ψ') (π' β ψ' - z • ψ')
  rw [← d, n] at this
  linarith

#print axioms holds
#print axioms tied
#print axioms happens
#print axioms idle
#print axioms reads
#print axioms silent
#print axioms told_course
#print axioms quiet
end Happens
