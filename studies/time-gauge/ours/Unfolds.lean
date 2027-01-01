import Within
import Nochoice
import Partless

/- **From an unchanging state to a history.** `Within` starts from a history, leaves out the time and finds the moments again. This page goes the other way. There is one state `Φ` that never changes, and there are clocks that agree with each other. No history is given. The page shows that the state contains one: a state for each time, that changes by the law and in which the clocks show the time. Everything that leaves at least one of the clocks alone sees only the even mixture of this history. -/
namespace Unfolds
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- **Clocks that agree in one state.** Nothing is said about a law.

* `separate`: the clocks do not disturb each other.
* `agree`: any two hands do the same to the state, up to `δ`.
* `clear`: each hand always shows something, up to rare cases. If every hand is exact, `ε = 0`. For a clock with a lowest energy, `ε ^ 2` is the chance that its energy is among the `K - 1` lowest steps. -/
structure Agree (b : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (δ ε : ℝ) : Prop where
  one : ‖Φ‖ = 1
  small : ∀ i, ‖b i‖ ≤ 1
  separate : ∀ i j, b i * b j = b j * b i
  agree : ∀ i j, ‖b i Φ - b j Φ‖ ≤ δ
  clear : ∀ i, 1 - ε ^ 2 ≤ ‖(b i ^ (K - 1)) Φ‖ ^ 2
  pos : 0 ≤ ε

/-- **Clocks that agree in a state that never changes.** Everything is said about the one state `Φ`.

* `rest`: the law `U` does nothing to the state.
* `ticks`: the law turns the hand of each clock at the rate `ω`. -/
structure Crowd (U : ℝ → V ≃ₗᵢ[ℂ] V) (b : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (ω δ ε : ℝ) : Prop extends Agree b Φ K δ ε where
  rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ
  ticks : ∀ t i v, b i (U t v) = turn (ω * t) • U t (b i v)
  runs : ω ≠ 0

omit [Fintype ι] in
/-- An operator that hardly shortens one state keeps the comparison of this state with all others. -/
theorem keeps {C : V →L[ℂ] V} (small : ∀ v, ‖C v‖ ≤ ‖v‖) {v : V} {ε : ℝ} (ε0 : 0 ≤ ε) (one : ‖v‖ = 1) (h : 1 - ε ^ 2 ≤ ‖C v‖ ^ 2) (x : V) : ‖⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ‖ ≤ ε * ‖x‖ := by
  set q : ℂ := ⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ with hq
  rcases eq_or_ne q 0 with z | z
  · rw [z, norm_zero]; positivity
  have n0 : 0 < ‖q‖ := norm_pos_iff.mpr z
  have d := discrim_le_zero (a := ‖q‖ ^ 2 * ε ^ 2) (b := -(2 * ‖q‖ ^ 2)) (c := ‖x‖ ^ 2) fun s => by
    have s1 := pow_le_pow_left₀ (norm_nonneg _) (small (((s : ℂ) * q) • v + x)) 2
    rw [map_add, map_smul, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_left, norm_smul, norm_smul, norm_mul, Complex.norm_real, one] at s1
    have e : RCLike.re (conj ((s : ℂ) * q) * ⟪C v, C x⟫_ℂ) - RCLike.re (conj ((s : ℂ) * q) * ⟪v, x⟫_ℂ) = s * ‖q‖ ^ 2 := by
      have t : conj ((s : ℂ) * q) * ⟪C v, C x⟫_ℂ - conj ((s : ℂ) * q) * ⟪v, x⟫_ℂ = ((s * ‖q‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_sub, ← hq, map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj q), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      rw [← map_sub, t]
      exact Complex.ofReal_re _
    have a : ‖s‖ ^ 2 = s * s := by rw [Real.norm_eq_abs, sq_abs, sq]
    have b1 : (‖s‖ * ‖q‖ * 1) ^ 2 = s * s * ‖q‖ ^ 2 := by rw [mul_one, mul_pow, a]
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

omit [Fintype ι] in
/-- Two operators that do not disturb each other and do nearly the same to a state still do nearly the same after `l` steps. -/
theorem stride {M c : V →L[ℂ] V} (hM : ‖M‖ ≤ 1) (hc : ‖c‖ ≤ 1) (com : M * c = c * M) {v : V} {δ : ℝ} (h : ‖M v - c v‖ ≤ δ) (l : ℕ) : ‖(M ^ l) v - (c ^ l) v‖ ≤ l * δ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k : (M ^ l) (c v) = c ((M ^ l) v) := DFunLike.congr_fun ((show Commute M c from com).pow_left l).eq v
    have e : (M ^ (l + 1)) v - (c ^ (l + 1)) v = (M ^ l) (M v - c v) + c ((M ^ l) v - (c ^ l) v) := by
      rw [map_sub, map_sub, k, pow_succ, pow_succ']
      simp only [ContinuousLinearMap.mul_apply]
      abel
    rw [e]
    have a := (Foretold.pow_small (fun v => (M.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hM)) l (M v - c v)).trans h
    have b := ((c.le_opNorm ((M ^ l) v - (c ^ l) v)).trans (mul_le_of_le_one_left (norm_nonneg _) hc)).trans ih
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} {Φ : V} {K : ℕ} {ω δ ε : ℝ}

section agree
variable (h : Agree b Φ K δ ε)
include h

theorem Agree.mean_small : ‖mean b‖ ≤ 1 := mean_le b h.small

theorem Agree.pow_le (l : ℕ) (v : V) : ‖(mean b ^ l) v‖ ≤ ‖v‖ := Foretold.pow_small (fun v => ((mean b).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.mean_small)) l v

omit [Fintype ι] in
theorem Agree.each_le (j : ι) (l : ℕ) (v : V) : ‖(b j ^ l) v‖ ≤ ‖v‖ := Foretold.pow_small (fun v => ((b j).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.small j))) l v

theorem Agree.mean_com (j : ι) : mean b * b j = b j * mean b := by
  rw [mean, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => h.separate i j)

/-- The average hand does what each hand does. -/
theorem Agree.near (j : ι) : ‖mean b Φ - b j Φ‖ ≤ δ := by
  haveI : Nonempty ι := ⟨j⟩
  have n0 : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  have r0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have e : mean b Φ - b j Φ = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (b i Φ - b j Φ) := by
    rw [mean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ n0, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ r0]
  exact (norm_sum_le_of_le _ fun i _ => h.agree i j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

omit [Fintype ι] in
theorem Agree.pos' [Nonempty ι] : 0 ≤ δ := (norm_nonneg _).trans (h.agree (Classical.arbitrary ι) (Classical.arbitrary ι))

/-- **Reading the clocks changes nothing for whoever leaves one clock alone.** `B` may be any thing, or a question about many things at once. It may also touch the clocks, all but one. Then turning the common hand by `l` steps changes what `B` shows by at most `(2 l δ + ε) ‖B‖`. -/
theorem Agree.leaves {j : ι} {B : V →L[ℂ] V} (apart : B * b j = b j * B) {l : ℕ} (hl : l < K) : ‖⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ (2 * (l * δ) + ε) * ‖B‖ := by
  set x := (mean b ^ l) Φ with hx
  set y := (b j ^ l) Φ with hy
  have d : ‖x - y‖ ≤ l * δ := stride h.mean_small (h.small j) (h.mean_com j) (h.near j) l
  have x1 : ‖x‖ ≤ 1 := (h.pow_le l Φ).trans_eq h.one
  have y1 : ‖y‖ ≤ 1 := (h.each_le j l Φ).trans_eq h.one
  have ld : 0 ≤ l * δ := (norm_nonneg _).trans d
  have k : B y = (b j ^ l) (B Φ) := DFunLike.congr_fun ((show Commute B (b j) from apart).pow_right l).eq Φ
  have c : 1 - ε ^ 2 ≤ ‖(b j ^ l) Φ‖ ^ 2 := by
    refine (h.clear j).trans ?_
    have : (b j ^ (K - 1)) Φ = (b j ^ (K - 1 - l)) ((b j ^ l) Φ) := by
      rw [← ContinuousLinearMap.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    gcongr
    exact h.each_le j _ _
  have a := keeps (h.each_le j l) h.pos h.one c (B Φ)
  rw [← k, ← hy] at a
  have e : ⟪x, B x⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = ⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ + (⟪y, B y⟫_ℂ - ⟪Φ, B Φ⟫_ℂ) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have p1 : ‖⟪x - y, B x⟫_ℂ‖ ≤ l * δ * ‖B‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul d ?_ (norm_nonneg _) ld)
    exact (B.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) x1)
  have p2 : ‖⟪y, B (x - y)⟫_ℂ‖ ≤ l * δ * ‖B‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖y‖ * ‖B (x - y)‖ ≤ 1 * (‖B‖ * (l * δ)) := mul_le_mul y1 ((B.le_opNorm _).trans (by gcongr)) (norm_nonneg _) zero_le_one
      _ = l * δ * ‖B‖ := by ring
  have p3 : ε * ‖B Φ‖ ≤ ε * ‖B‖ := by
    have := h.pos
    gcongr
    exact (B.le_opNorm Φ).trans_eq (by rw [h.one, mul_one])
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ⟪x - y, B x⟫_ℂ ⟪y, B (x - y)⟫_ℂ]

/-- The same on average over the first `K` steps. -/
theorem Agree.level (hK : K ≠ 0) {j : ι} {B : V →L[ℂ] V} (apart : B * b j = b j * B) : ‖(K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ ((K - 1) * δ + ε) * ‖B‖ := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have e : (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, (⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ c0]
  have s : ∑ l ∈ Finset.range K, ((l : ℕ) : ℝ) = K * (K - 1) / 2 := by
    have := Finset.sum_range_id_mul_two K
    have c : ((∑ l ∈ Finset.range K, l : ℕ) : ℝ) * 2 = K * (K - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one]
    push_cast at c
    linarith
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ k0]
  refine (norm_sum_le_of_le _ fun l hl => h.leaves apart (Finset.mem_range.mp hl)).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **The state is the even mixture of its moments** for whoever leaves one clock alone. No law is used here. The `K` questions "is it the moment `k`?" are asked one after the other, each in the state `Φ`, and the answers of `B` are averaged. -/
theorem Agree.mixture (hK : K ≠ 0) {j : ι} {B : V →L[ℂ] V} (apart : B * b j = b j * B) :
    ‖(K : ℂ)⁻¹ * ∑ k : Fin K, ⟪ask (mean b) K (mark K ^ (k : ℕ)) Φ, B (ask (mean b) K (mark K ^ (k : ℕ)) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ ((K - 1) * δ + ε) * ‖B‖ := by
  rw [asks hK]
  exact h.level hK apart

/-- **In what the question for a moment leaves, every clock shows this moment**, up to `√K δ + 2 / √K`. -/
theorem Agree.shown {z : ℂ} (hz : ‖z‖ = 1) (i : ι) : ‖b i (ask (mean b) K z Φ) - z • ask (mean b) K z Φ‖ ≤ √K * δ + 2 / √K := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have com : b i (ask (mean b) K z Φ) = ask (mean b) K z (b i Φ) := by
    have c : Commute (b i) (mean b) := (h.mean_com i).symm
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ (DFunLike.congr_fun (c.pow_right l).eq Φ))
  have tel : ask (mean b) K z (mean b Φ) - z • ask (mean b) K z Φ = (((√K)⁻¹ : ℝ) : ℂ) • z • (conj z ^ K • (mean b ^ K) Φ - Φ) := by
    have t := Finset.sum_range_sub (fun l => conj z ^ l • (mean b ^ l) Φ) K
    simp only [pow_zero, one_smul, ContinuousLinearMap.one_apply] at t
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rw [smul_comm z, ← smul_sub, ← t, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_sub, smul_smul z, smul_smul z, pow_succ', ← mul_assoc, zz, one_mul, show (mean b ^ (l + 1)) Φ = (mean b ^ l) (mean b Φ) by rw [pow_succ]; rfl]
  have sq : (√K)⁻¹ * K = √K := by
    rcases Nat.eq_zero_or_pos K with rfl | k
    · simp
    · have : (0 : ℝ) < √K := Real.sqrt_pos.mpr (by exact_mod_cast k)
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg K)]
  have p1 : ‖ask (mean b) K z (b i Φ - mean b Φ)‖ ≤ √K * δ := by
    refine ((ask (mean b) K z).le_of_opNorm_le (ask_small h.mean_small K hz) _).trans ?_
    rw [sq, norm_sub_rev]
    gcongr
    exact h.near i
  have p2 : ‖ask (mean b) K z (mean b Φ) - z • ask (mean b) K z Φ‖ ≤ 2 / √K := by
    rw [tel, norm_smul, norm_smul, hz, one_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul, h.one]
    linarith [(h.pow_le K Φ).trans_eq h.one]
  have e : b i (ask (mean b) K z Φ) - z • ask (mean b) K z Φ = ask (mean b) K z (b i Φ - mean b Φ) + (ask (mean b) K z (mean b Φ) - z • ask (mean b) K z Φ) := by
    rw [com, map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add p1 p2)

end agree

section crowd
variable (h : Crowd U b Φ K ω δ ε)
include h

theorem Crowd.mean_ticks (t : ℝ) (v : V) : mean b (U t v) = turn (ω * t) • U t (mean b v) := by
  simp only [mean_apply, h.ticks, map_smul, map_sum, ← Finset.smul_sum]
  rw [smul_comm]

omit [Fintype ι] in
theorem Crowd.phase (t : ℝ) : ∃ p : ℂ, ‖p‖ = 1 ∧ U t Φ = p • Φ := by
  obtain ⟨p, hp⟩ := h.rest t
  refine ⟨p, ?_, hp⟩
  have := (U t).norm_map Φ
  rwa [hp, norm_smul, h.one, mul_one] at this

/-- **The law comes along.** It takes what the question for `z` leaves to what the question for the later moment leaves. -/
theorem Crowd.moves (t : ℝ) (K' : ℕ) (z : ℂ) (v : V) : U t (ask (mean b) K' z v) = ask (mean b) K' (z * turn (ω * t)) (U t v) := by
  have uu : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have p : ∀ l : ℕ, U t ((mean b ^ l) v) = conj (turn (ω * t)) ^ l • (mean b ^ l) (U t v) := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      have e : ∀ w, (mean b ^ (l + 1)) w = mean b ((mean b ^ l) w) := fun w => by rw [pow_succ']; rfl
      have k := h.mean_ticks t ((mean b ^ l) v)
      rw [ih, map_smul] at k
      rw [e, e, pow_succ', mul_smul, k, smul_smul, uu, one_smul]
  simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum, p]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [smul_smul, map_mul, mul_pow]

/-- All moments weigh the same. -/
theorem Crowd.alike (t : ℝ) : ‖ask (mean b) K (turn (ω * t)) Φ‖ = ‖ask (mean b) K 1 Φ‖ := by
  obtain ⟨p, p1, hp⟩ := h.phase t
  have := h.moves t K 1 Φ
  rw [hp, map_smul, one_mul] at this
  rw [← LinearIsometryEquiv.norm_map (U t) (ask (mean b) K 1 Φ), this, norm_smul, p1, one_mul]

/-- How much a moment weighs: nearly one. -/
theorem Crowd.weight [Nonempty ι] (hK : K ≠ 0) : |‖ask (mean b) K 1 Φ‖ ^ 2 - 1| ≤ (K - 1) * δ + ε := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have m := h.mixture hK (j := Classical.arbitrary ι) (B := 1) (by rw [one_mul, mul_one])
  have e : ∀ k : Fin K, ⟪ask (mean b) K (mark K ^ (k : ℕ)) Φ, (1 : V →L[ℂ] V) (ask (mean b) K (mark K ^ (k : ℕ)) Φ)⟫_ℂ = ((‖ask (mean b) K 1 Φ‖ ^ 2 : ℝ) : ℂ) := fun k => by
    have q : mark K ^ (k : ℕ) = turn (ω * (2 * Real.pi * (k : ℕ) / K / ω)) := by rw [mark_turn, mul_div_cancel₀ _ h.runs]
    rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, q, h.alike]
    push_cast
    rfl
  have o : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ c0, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, h.one] at m
  have r : ((‖ask (mean b) K 1 Φ‖ ^ 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) ^ 2 = ((‖ask (mean b) K 1 Φ‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  have nn : 0 ≤ (K - 1 : ℝ) * δ + ε := by
    have := h.pos'
    have := h.pos
    have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    have := mul_nonneg (sub_nonneg.mpr k1) ‹0 ≤ δ›
    linarith
  calc |‖ask (mean b) K 1 Φ‖ ^ 2 - 1| = ‖((‖ask (mean b) K 1 Φ‖ ^ 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) ^ 2‖ := by rw [r, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((K - 1) * δ + ε) * ‖(1 : V →L[ℂ] V)‖ := m
    _ ≤ _ := mul_le_of_le_one_right nn o

end crowd

/-- **The state at the time `t`.** It is what the unchanging state `Φ` becomes when the clocks are asked whether they show the time `t`, brought back to the length one. Only the clocks and the state `Φ` are used. -/
noncomputable def told (b : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (ω : ℝ) (t : ℝ) : V := ((‖ask (mean b) K 1 Φ‖⁻¹ : ℝ) : ℂ) • ask (mean b) K (turn (ω * t)) Φ

section circle
variable {T : ℝ} [Fact (0 < T)]

omit [Fintype ι] in
/-- The average over the whole dial leaves only equal steps. -/
theorem dialled {M : V →L[ℂ] V} (small : ‖M‖ ≤ 1) (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (B : V →L[ℂ] V) (v : V) :
    overall (fun g : AddCircle T => ⟪ask M K (turn (ω * Anyhow.when g)) v, B (ask M K (turn (ω * Anyhow.when g)) v)⟫_ℂ) = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(M ^ l) v, B ((M ^ l) v)⟫_ℂ := by
  obtain ⟨m, hm⟩ := round
  have k0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hf : Held fun g : AddCircle T => ask M K (turn (ω * Anyhow.when g)) v := ⟨_, fun g => (ask M K _).le_of_opNorm_le (ask_small small K (turn_norm _)) v⟩
  have hB : Held fun g : AddCircle T => B (ask M K (turn (ω * Anyhow.when g)) v) := by simpa using (held_const (G := AddCircle T) B).pushed hf 0
  refine overall_even (hf.inner hB) fun η hη => ⟨K - 1, ((2 * Real.pi / (ω * K) : ℝ) : AddCircle T), fun g => ?_⟩
  set z := turn (ω * Anyhow.when g) with hz
  have z1 : ‖z‖ = 1 := turn_norm _
  have zz : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, z1]; simp
  have w : ∀ k : ℕ, turn (ω * Anyhow.when (g + k • ((2 * Real.pi / (ω * K) : ℝ) : AddCircle T))) = z * mark K ^ k := fun k => by
    have c : ((Anyhow.when (g + k • ((2 * Real.pi / (ω * K) : ℝ) : AddCircle T)) : ℝ) : AddCircle T) = ((Anyhow.when g + k * (2 * Real.pi / (ω * K)) : ℝ) : AddCircle T) := by
      rw [Anyhow.when_coe, AddCircle.coe_add, Anyhow.when_coe, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    rw [Anyhow.wrap hm c, Anyhow.turn_split, ← hz, mark_turn]
    congr 2
    field_simp
  have a : ∀ k : ℕ, ask M K (z * mark K ^ k) v = ask (conj z • M) K (mark K ^ k) v := fun k => by
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_pow, ContinuousLinearMap.smul_apply, smul_smul, map_mul, mul_pow, mul_comm]
  have s : ∑ k ∈ Finset.range K, ⟪ask M K (turn (ω * Anyhow.when (g + k • ((2 * Real.pi / (ω * K) : ℝ) : AddCircle T)))) v, B (ask M K (turn (ω * Anyhow.when (g + k • ((2 * Real.pi / (ω * K) : ℝ) : AddCircle T)))) v)⟫_ℂ = ∑ l ∈ Finset.range K, ⟪(M ^ l) v, B ((M ^ l) v)⟫_ℂ := by
    simp only [w, a]
    rw [← Fin.sum_univ_eq_sum_range fun k => ⟪ask (conj z • M) K (mark K ^ k) v, B (ask (conj z • M) K (mark K ^ k) v)⟫_ℂ, asks hK]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_pow, ContinuousLinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, map_pow, Complex.conj_conj, ← mul_pow, mul_comm z, zz, one_pow, one_mul]
  have n : ((K - 1 : ℕ) : ℂ) + 1 = K := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK)]; push_cast; ring
  rw [show K - 1 + 1 = K from Nat.succ_pred_eq_of_ne_zero hK, n, s, sub_self, norm_zero]
  exact hη.le

/-- **A history comes out of a state that never changes.** Nothing is given but the state `Φ`, the law `U` that does nothing to it, and clocks that agree with each other in it (`Crowd`). Let `K` be a number of moments with `(K - 1) δ + ε ≤ 1 / 2`, and let the hands go round a whole number of times in the stretch `T`. Then the states `told b Φ K ω t`, which are made from `Φ` with the clocks alone, are a history:

* **It has the law.** The state at the time `t + s` is what the law makes in the time `s` of the state at the time `t`.
* **The clocks show the time in it**, each of them, up to `2 (√K δ + 2 / √K)`. This is what `Within` asks of a history.
* **The state `Φ` is the even mixture of this history** for everything that leaves at least one clock alone: `B` shows in `Φ` the average over all times of what it shows in the history, up to `4 ((K - 1) δ + ε) ‖B‖`. -/
theorem Crowd.history (h : Crowd U b Φ K ω δ ε) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (fits : (K - 1) * δ + ε ≤ 1 / 2) [Nonempty ι] :
    (∀ s t, ∃ p : ℂ, ‖p‖ = 1 ∧ told b Φ K ω (t + s) = p • U s (told b Φ K ω t)) ∧
    (∀ i, Clock (fun _ => b i) (told b Φ K ω) T ω (2 * (√K * δ + 2 / √K))) ∧
    ∀ (j : ι) (B : V →L[ℂ] V), B * b j = b j * B → ‖(given T (told b Φ K ω) 1 fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 4 * ((K - 1) * δ + ε) * ‖B‖ := by
  set N := ‖ask (mean b) K 1 Φ‖ with hN
  have w := h.weight hK
  rw [← hN] at w
  have w1 := abs_le.mp w
  have N2 : 1 / 2 ≤ N ^ 2 := by linarith [w1.1]
  have N0 : 0 < N := by
    rcases (norm_nonneg (ask (mean b) K 1 Φ)).eq_or_lt with z | z
    · rw [← hN] at z
      rw [← z] at N2
      norm_num at N2
    · exact z
  have Ni : N⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ N0 two_pos]
    by_contra hh
    push_neg at hh
    nlinarith
  have Nn : ‖((N⁻¹ : ℝ) : ℂ)‖ = N⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr N0.le)]
  refine ⟨fun s t => ?_, fun i => ⟨fun t _ _ => ?_, fun _ _ _ => h.small i, fun t _ _ => ?_, h.runs, round⟩, fun j B apart => ?_⟩
  · obtain ⟨p, p1, hp⟩ := h.phase s
    have p0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [p1]; exact one_ne_zero)
    refine ⟨p⁻¹, by rw [norm_inv, p1, inv_one], ?_⟩
    rw [told, told, map_smul, h.moves, hp, map_smul, ← Anyhow.turn_split, smul_comm p⁻¹, smul_smul p⁻¹, inv_mul_cancel₀ p0, one_smul]
  · rw [told, norm_smul, h.alike, ← hN, Nn, inv_mul_cancel₀ N0.ne']
  · have e : b i (told b Φ K ω t) - turn (ω * t) • told b Φ K ω t = ((N⁻¹ : ℝ) : ℂ) • (b i (ask (mean b) K (turn (ω * t)) Φ) - turn (ω * t) • ask (mean b) K (turn (ω * t)) Φ) := by
      rw [told, map_smul, smul_sub, smul_comm (turn (ω * t))]
    have s := h.shown (turn_norm (ω * t)) i
    rw [e, norm_smul, Nn]
    exact mul_le_mul Ni s (norm_nonneg _) zero_le_two
  · have g1 : (given T (told b Φ K ω) 1 fun _ => B) = ((N⁻¹ : ℝ) : ℂ) ^ 2 * ((K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ) := by
      rw [← dialled h.mean_small h.runs round hK B Φ, ← overall_smul]
      · refine congrArg overall (funext fun g => ?_)
        simp only [Pi.one_apply, ContinuousLinearMap.one_apply, told]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← hN]
        ring
      · have hf : Held fun g : AddCircle T => ask (mean b) K (turn (ω * Anyhow.when g)) Φ := ⟨_, fun g => (ask (mean b) K _).le_of_opNorm_le (ask_small h.mean_small K (turn_norm _)) Φ⟩
        exact hf.inner (by simpa using (held_const (G := AddCircle T) B).pushed hf 0)
    have lv := h.level hK apart
    set X := (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ with hX
    set q := ⟪Φ, B Φ⟫_ℂ with hq
    have q1 : ‖q‖ ≤ ‖B‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [h.one, one_mul]
      exact (B.le_opNorm Φ).trans_eq (by rw [h.one, mul_one])
    have ne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    have e : ((N⁻¹ : ℝ) : ℂ) ^ 2 * X - q = ((N⁻¹ : ℝ) : ℂ) ^ 2 * ((X - q) - ((N ^ 2 - 1 : ℝ) : ℂ) * q) := by
      push_cast
      field_simp
      ring
    have Ns : ‖((N⁻¹ : ℝ) : ℂ) ^ 2‖ ≤ 2 := by
      rw [norm_pow, Nn, inv_pow, inv_le_comm₀ (by positivity) two_pos]
      linarith
    have r : ‖(X - q) - ((N ^ 2 - 1 : ℝ) : ℂ) * q‖ ≤ 2 * (((K - 1) * δ + ε) * ‖B‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, two_mul]
      exact add_le_add lv (mul_le_mul w q1 (norm_nonneg _) ((abs_nonneg _).trans w))
    rw [g1, e, norm_mul]
    calc _ ≤ 2 * (2 * (((K - 1) * δ + ε) * ‖B‖)) := mul_le_mul Ns r (norm_nonneg _) zero_le_two
      _ = _ := by ring

end circle

section further
variable (h : Crowd U b Φ K ω δ ε)
include h

/-- The steps of the common hand are at right angles, because the law turns them at different rates. -/
theorem Crowd.turns : Turns (mean b) Φ := turning (go := fun t => (U t).toLinearIsometry) h.one h.rest h.runs h.mean_ticks

/-- **Different moments can be told apart**, up to `(K - 1) δ + ε`. The moments are `K` equal steps on the dial. -/
theorem Crowd.apart [Nonempty ι] (hK : K ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) {k : ℕ} (k0 : k ≠ 0) (kK : k < K) : ‖⟪ask (mean b) K (z * mark K ^ k) Φ, ask (mean b) K z Φ⟫_ℂ‖ ≤ (K - 1) * δ + ε := by
  have r0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have sq : (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * (((√(K : ℝ))⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt r0.le]
    push_cast
    rfl
  set x : ℕ → V := fun l => (mean b ^ l) Φ with hx
  have ex : ∀ w, ask (mean b) K w Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj w ^ l • x l := fun w => by
    rw [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rfl
  have t1 : mark K ^ k ≠ 1 := fun e => k0 (Nat.eq_zero_of_dvd_of_lt ((mark_prim hK).dvd_of_pow_eq_one k e) kK)
  have t2 : (mark K ^ k) ^ K = 1 := by rw [← pow_mul, mul_comm, pow_mul, (mark_prim hK).pow_eq_one, one_pow]
  have in1 : ⟪ask (mean b) K (z * mark K ^ k) Φ, ask (mean b) K z Φ⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, (mark K ^ k) ^ l * ((‖x l‖ ^ 2 : ℝ) : ℂ) := by
    rw [ex, ex, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, sq, sum_inner]
    refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    rw [inner_sum, Finset.sum_eq_single l]
    · have n : ⟪x l, x l⟫_ℂ = ((‖x l‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [inner_smul_left, inner_smul_right, n, map_pow, Complex.conj_conj, mul_pow]
      have : z ^ l * conj z ^ l = 1 := by rw [← mul_pow, zz, one_pow]
      linear_combination (mark K ^ k) ^ l * ((‖x l‖ ^ 2 : ℝ) : ℂ) * this
    · intro m _ hm
      rw [inner_smul_left, inner_smul_right, h.turns l m hm.symm, mul_zero, mul_zero]
    · exact fun e => absurd hl e
  have in2 : ∑ l ∈ Finset.range K, (mark K ^ k) ^ l * ((‖x l‖ ^ 2 : ℝ) : ℂ) = ∑ l ∈ Finset.range K, (mark K ^ k) ^ l * ((‖x l‖ ^ 2 - 1 : ℝ) : ℂ) := by
    have := around t1 t2
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have lv := h.level hK (j := Classical.arbitrary ι) (B := 1) (by rw [one_mul, mul_one])
  have o : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have x1 : ∀ l, ‖x l‖ ^ 2 ≤ 1 := fun l => by
    have := pow_le_pow_left₀ (norm_nonneg _) ((h.pow_le l Φ).trans_eq h.one) 2
    rwa [one_pow] at this
  have key : (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, (1 - ‖x l‖ ^ 2) ≤ (K - 1) * δ + ε := by
    have e : (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, (1 : V →L[ℂ] V) ((mean b ^ l) Φ)⟫_ℂ - ⟪Φ, (1 : V →L[ℂ] V) Φ⟫_ℂ = ((-((K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, (1 - ‖x l‖ ^ 2)) : ℝ) : ℂ) := by
      simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, h.one]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ r0.ne']
      push_cast
      simp only [hx]
      ring_nf
      rfl
    have nn : 0 ≤ (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, (1 - ‖x l‖ ^ 2) := mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => sub_nonneg.mpr (x1 l))
    rw [e, Complex.norm_real, norm_neg, Real.norm_of_nonneg nn] at lv
    refine lv.trans (mul_le_of_le_one_right ?_ o)
    have := h.pos'
    have := h.pos
    have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    have := mul_nonneg (sub_nonneg.mpr k1) ‹0 ≤ δ›
    linarith
  rw [in1, in2, norm_mul, norm_inv, Complex.norm_natCast]
  refine le_trans ?_ key
  gcongr
  refine norm_sum_le_of_le _ fun l _ => ?_
  rw [norm_mul, norm_pow, norm_pow, mark_norm, one_pow, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (x1 l))]

/-- **One clock has to be left alone.** Whoever could reach the whole universe, with all its clocks, could tell the unchanging state from the mixture of its moments. The question "is the universe in the state `Φ`?" has the chance one in `Φ`. In the mixture of the `K` moments its chance is only about `1 / K`. The moments are not brought to the length one here, and with their own lengths the sum is exactly `1 / K`. -/
theorem Crowd.noticed (hK : K ≠ 0) : (K : ℝ)⁻¹ * ∑ k : Fin K, ‖⟪Φ, ask (mean b) K (mark K ^ (k : ℕ)) Φ⟫_ℂ‖ ^ 2 = 1 / K := by
  have k0 : 0 < K := Nat.pos_of_ne_zero hK
  have r0 : (0 : ℝ) < K := by exact_mod_cast k0
  have e : ∀ k : Fin K, ‖⟪Φ, ask (mean b) K (mark K ^ (k : ℕ)) Φ⟫_ℂ‖ ^ 2 = (K : ℝ)⁻¹ := fun k => by
    have : ⟪Φ, ask (mean b) K (mark K ^ (k : ℕ)) Φ⟫_ℂ = (((√K)⁻¹ : ℝ) : ℂ) := by
      rw [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, inner_smul_right, inner_sum, Finset.sum_eq_single 0]
      · simp [inner_self_eq_norm_sq_to_K, h.one]
      · intro l _ hl
        rw [ContinuousLinearMap.smul_apply, inner_smul_right]
        have := h.turns 0 l hl.symm
        rw [pow_zero, ContinuousLinearMap.one_apply] at this
        rw [this, mul_zero]
      · exact fun e => absurd (Finset.mem_range.mpr k0) e
    rw [this, Complex.norm_real, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt r0.le]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ r0.ne', mul_one, one_div]

omit [Fintype ι] h in
/-- **It does not matter which clocks are asked.** Let `M` and `M'` be two hands that do not disturb each other and do the same to `Φ`, up to `δ`. For example the common hands of two groups of clocks. Then they find the same moments, up to `√K (K - 1) δ / 2`. -/
theorem either {M M' : V →L[ℂ] V} (hM : ‖M‖ ≤ 1) (hM' : ‖M'‖ ≤ 1) (com : M * M' = M' * M) {v : V} (hd : ‖M v - M' v‖ ≤ δ) (hK : K ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) : ‖ask M K z v - ask M' K z v‖ ≤ √K * ((K - 1) * δ / 2) := by
  have r0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr r0
  have s : ∑ l ∈ Finset.range K, ((l : ℕ) : ℝ) = K * (K - 1) / 2 := by
    have := Finset.sum_range_id_mul_two K
    have c : ((∑ l ∈ Finset.range K, l : ℕ) : ℝ) * 2 = K * (K - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one]
    push_cast at c
    linarith
  have e : ask M K z v - ask M' K z v = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • ((M ^ l) v - (M' ^ l) v) := by
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => (smul_sub _ _ _).symm)
  rw [e, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
  have st : ∀ l ∈ Finset.range K, ‖conj z ^ l • ((M ^ l) v - (M' ^ l) v)‖ ≤ (l : ℝ) * δ := fun l _ => by
    rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
    exact stride hM hM' com hd l
  refine (norm_sum_le_of_le _ st).trans_eq ?_
  · rw [← Finset.sum_mul, s, ← mul_assoc, Real.mul_self_sqrt r0.le]
    ring

end further

section world
variable [CompleteSpace V]

omit [Fintype ι] in
/-- **Every universe with an outside time and such clocks is of this kind when the outside time is left out.** Let the state `Φ` change by the law `U` in an outside time. Let the clocks agree in it and let the law turn their hands. Then the universe without the outside time (`Anyhow`) is in a state that never changes, and the same clocks agree in it as well. So `Crowd.history` gives a history with the law back, and nothing but this state is used. -/
theorem seen (one : ‖Φ‖ = 1) (small : ∀ i, ‖b i‖ ≤ 1) (separate : ∀ i j, b i * b j = b j * b i) (ticks : ∀ t i v, b i (U t v) = turn (ω * t) • U t (b i v)) (runs : ω ≠ 0) (agree : ∀ i j, ‖b i Φ - b j Φ‖ ≤ δ) (clear : ∀ i, 1 - ε ^ 2 ≤ ‖(b i ^ (K - 1)) Φ‖ ^ 2) (pos : 0 ≤ ε) :
    Crowd (Anyhow.go U) (fun i => thing ℝ (b i)) (Anyhow.still U Φ) K ω δ ε where
  one := (Anyhow.still_norm U Φ).trans one
  rest t := ⟨1, by rw [one_smul]; exact Anyhow.go_still U t Φ⟩
  small i := (thing_norm (b i)).trans_le (small i)
  separate i j := by rw [← map_mul, ← map_mul, separate]
  ticks t i v := Anyhow.go_thing (Anyhow.turn_split ω) (ticks · i) t v
  runs := runs
  agree i j := by
    have hf := Anyhow.history_held U Φ
    have e : thing ℝ (b i) (Anyhow.still U Φ) - thing ℝ (b j) (Anyhow.still U Φ) = as fun t => (b i - b j) (U t Φ) := by
      rw [← ContinuousLinearMap.sub_apply, ← map_sub, Anyhow.still, thing_as _ hf]
    rw [e, as_norm (c := ‖b i Φ - b j Φ‖) fun t => by rw [ContinuousLinearMap.sub_apply, ticks, ticks, ← smul_sub, ← map_sub, norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]]
    exact agree i j
  clear i := by
    have p : ∀ (l : ℕ) t, ‖(b i ^ l) (U t Φ)‖ = ‖(b i ^ l) Φ‖ := fun l t => by
      have : ∀ l : ℕ, (b i ^ l) (U t Φ) = turn (ω * t) ^ l • U t ((b i ^ l) Φ) := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          have e : ∀ w, (b i ^ (l + 1)) w = b i ((b i ^ l) w) := fun w => by rw [pow_succ']; rfl
          rw [e, e, ih, map_smul, ticks, smul_smul, ← pow_succ]
      rw [this, norm_smul, norm_pow, turn_norm, one_pow, one_mul, LinearIsometryEquiv.norm_map]
    rw [Anyhow.still, Anyhow.thing_pow _ _ (Anyhow.history_held U Φ), as_norm (p (K - 1))]
    exact clear i
  pos := pos

end world

section example_
/- Two clocks and nothing else. Their hands stand at the angles `g.1` and `g.2`, and the law moves both. -/

/-- The angle of one of the two clocks. -/
noncomputable def angle (i : Bool) (g : ℝ × ℝ) : ℂ := turn (if i then g.1 else g.2)

theorem angle_norm (i : Bool) (g : ℝ × ℝ) : ‖angle i g‖ = 1 := turn_norm _

theorem angle_add (i : Bool) (g s : ℝ × ℝ) : angle i (g + s) = angle i g * angle i s := by
  cases i <;> simp [angle, turn_add, mul_comm]

/-- The angle between the two hands. The law does not change it. -/
noncomputable def between (g : ℝ × ℝ) : ℂ := turn (g.1 - g.2)

theorem between_norm (g : ℝ × ℝ) : ‖between g‖ = 1 := turn_norm _

/-- Two clocks that are entangled: only the angle between their hands is nearly fixed. Where each of them points is not fixed at all. -/
noncomputable def pair (L : ℕ) : World (ℝ × ℝ) ℂ := as fun g => Peaked.kernel L (between g)

theorem pair_held (L : ℕ) : Held fun g : ℝ × ℝ => Peaked.kernel L (between g) := ⟨_, fun g => Peaked.kernel_le L (between_norm g)⟩

theorem pair_norm {L : ℕ} (hL : L ≠ 0) : ‖pair L‖ = 1 := by
  have r0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hp : ∀ l : ℕ, Held fun g : ℝ × ℝ => between g ^ l := fun l => ⟨1, fun g => by rw [norm_pow, between_norm, one_pow]⟩
  have e : pair L = (((√L)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range L, as (fun g : ℝ × ℝ => between g ^ l) := by
    rw [← as_sum _ hp, ← as_smul _ (by
      refine ⟨L, fun g => (norm_sum_le_of_le _ fun l _ => (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)⟩
      rw [norm_pow, between_norm, one_pow])]
    rfl
  have o : ∀ l < L, ∀ k < L, l ≠ k → ⟪as (fun g : ℝ × ℝ => between g ^ l), as (fun g : ℝ × ℝ => between g ^ k)⟫_ℂ = 0 := fun l _ k _ hlk => by
    have d : (k : ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlk.symm)
    rw [as_inner (hp l) (hp k)]
    refine overall_turning (s := ((Real.pi / (k - l), 0) : ℝ × ℝ)) (c := -1) ((hp l).inner (hp k)) (by norm_num) fun g => ?_
    have m : between (g + (Real.pi / (k - l), 0)) = between g * turn (Real.pi / (k - l)) := by
      rw [between, between, mul_comm, ← turn_add]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    have pw : ∀ (n : ℕ) (x : ℝ), turn x ^ n = turn (n * x) := fun n x => by
      rw [turn, turn, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have c : conj (turn (Real.pi / (k - l)) ^ l) * turn (Real.pi / (k - l)) ^ k = -1 := by
      have a : conj (turn (l * (Real.pi / (k - l)))) = turn (-(l * (Real.pi / (k - l)))) := by
        rw [turn, turn, ← Complex.exp_conj]
        simp
      rw [pw, pw, a, mul_comm, ← turn_add, show -(l * (Real.pi / (k - l))) + k * (Real.pi / (k - l)) = Real.pi by field_simp; ring, turn, Complex.exp_pi_mul_I]
    simp only [RCLike.inner_apply, m, mul_pow, map_mul]
    linear_combination (between g ^ k * conj (between g ^ l)) * c
  have n1 : ∀ l : ℕ, ‖as (fun g : ℝ × ℝ => between g ^ l)‖ = 1 := fun l => as_norm fun g => by rw [norm_pow, between_norm, one_pow]
  have sq : ‖pair L‖ ^ 2 = 1 := by
    rw [e, norm_smul, mul_pow, Partless.sum_sq L o, Complex.norm_real, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt r0.le]
    simp only [n1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ r0.ne'
  nlinarith [norm_nonneg (pair L), sq_nonneg (‖pair L‖ - 1)]

/-- **Two clocks are enough, and nothing else is there.** The universe consists of two clocks. Its state never changes, and neither clock points anywhere. But the clocks are entangled, so that their hands agree as well as one likes. The conditions of `Crowd` hold for every number of moments `K`, with exact hands, `ε = 0`. If `L` is so large that `(K - 1) 2 / √L ≤ 1 / 2`, a history comes out in which both clocks turn. There is no outside time, no label and no further reference: each clock has only the other one. -/
theorem two {L : ℕ} (hL : L ≠ 0) (K : ℕ) : Crowd (fun t : ℝ => Anyhow.go (Nochoice.idle (ℝ × ℝ) ℂ) (t, t)) (fun i : Bool => Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ)) (pair L) K 1 (2 / √L) 0 where
  one := pair_norm hL
  rest t := ⟨1, by
    rw [one_smul, pair, Anyhow.go_as _ _ (pair_held L)]
    refine congrArg as (funext fun g => ?_)
    have : between (g - (t, t)) = between g := by simp [between]
    rw [this]
    rfl⟩
  small i := (Nochoice.spun_small (angle_norm i) _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
  separate i j := agree fun f hf => by
    have h1 : ∀ i, Held fun g => angle i g • (1 : ℂ →L[ℂ] ℂ) (f g) := fun i => by
      obtain ⟨C, hC⟩ := hf
      exact ⟨C, fun g => by rw [norm_smul, angle_norm, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
    simp only [ContinuousLinearMap.mul_apply]
    rw [Nochoice.spun_as (angle_norm j) _ hf, Nochoice.spun_as (angle_norm i) _ (h1 j), Nochoice.spun_as (angle_norm i) _ hf, Nochoice.spun_as (angle_norm j) _ (h1 i)]
    refine congrArg as (funext fun g => ?_)
    simp only [ContinuousLinearMap.one_apply]
    rw [smul_comm]
  ticks t i v := by
    have := Nochoice.spun_turns (angle_norm i) (angle_add i) (1 : ℂ →L[ℂ] ℂ) (t, t) v
    rw [this, one_mul]
    congr 1
    cases i <;> rfl
  runs := one_ne_zero
  agree i j := by
    have hf := pair_held L
    have h1 : ∀ i, Held fun g => angle i g • (1 : ℂ →L[ℂ] ℂ) (Peaked.kernel L (between g)) := fun i => by
      obtain ⟨C, hC⟩ := hf
      exact ⟨C, fun g => by rw [norm_smul, angle_norm, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
    have bound : ∀ g, ‖angle true g - angle false g‖ = ‖between g - 1‖ := fun g => by
      have : angle true g = between g * angle false g := by
        simp only [angle, between, if_true]
        rw [mul_comm, ← turn_add]
        simp
      rw [this, show between g * angle false g - angle false g = (between g - 1) * angle false g by ring, norm_mul, angle_norm, mul_one]
    have both : ∀ g, ‖angle i g - angle j g‖ ≤ ‖between g - 1‖ := fun g => by
      cases i <;> cases j
      · simp
      · rw [norm_sub_rev, bound]
      · rw [bound]
      · simp
    have e : Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) (pair L) - Nochoice.spun (angle j) (1 : ℂ →L[ℂ] ℂ) (pair L) = as fun g => (angle i g - angle j g) • Peaked.kernel L (between g) := by
      rw [pair, Nochoice.spun_as (angle_norm i) _ hf, Nochoice.spun_as (angle_norm j) _ hf, sub_eq_add_neg, ← neg_one_smul ℂ (as _), ← as_smul _ (h1 j), ← as_add (h1 i) (show Held fun g => (-1 : ℂ) • angle j g • (1 : ℂ →L[ℂ] ℂ) (Peaked.kernel L (between g)) from (h1 j).smul (-1))]
      refine congrArg as (funext fun g => ?_)
      simp only [ContinuousLinearMap.one_apply, smul_eq_mul]
      ring
    rw [e]
    refine Ourtime.as_le (by positivity) fun g => ?_
    rw [norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (both g) (norm_nonneg _)).trans (Peaked.kernel_far L (between_norm g))
  clear i := by
    have c : ∀ x : World (ℝ × ℝ) ℂ, ‖Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) x‖ = ‖x‖ := fun x => by
      refine every (p := fun x => ‖Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) x‖ = ‖x‖) (isClosed_eq (Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ)).continuous.norm continuous_norm) (fun f hf => ?_) x
      have h1 : Held fun g => angle i g • (1 : ℂ →L[ℂ] ℂ) (f g) := by
        obtain ⟨C, hC⟩ := hf
        exact ⟨C, fun g => by rw [norm_smul, angle_norm, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
      beta_reduce
      rw [Nochoice.spun_as (angle_norm i) _ hf, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), as_sq h1, as_sq hf]
      refine congrArg (fun f => (overall f).re) (funext fun g => ?_)
      have k : conj (angle i g) * angle i g = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, angle_norm]; simp
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, k, one_mul]
      rfl
    have p : ∀ l : ℕ, ‖(Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) ^ l) (pair L)‖ = 1 := fun l => by
      induction l with
      | zero => simpa using pair_norm hL
      | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, c, ih]
    rw [p]
    norm_num
  pos := le_rfl

end example_

#print axioms keeps
#print axioms stride
#print axioms Agree.mean_small
#print axioms Agree.pow_le
#print axioms Agree.each_le
#print axioms Agree.mean_com
#print axioms Agree.near
#print axioms Agree.pos'
#print axioms Agree.leaves
#print axioms Agree.level
#print axioms Agree.mixture
#print axioms Agree.shown
#print axioms Crowd.mean_ticks
#print axioms Crowd.phase
#print axioms Crowd.moves
#print axioms Crowd.alike
#print axioms Crowd.weight
#print axioms dialled
#print axioms Crowd.history
#print axioms Crowd.turns
#print axioms Crowd.apart
#print axioms Crowd.noticed
#print axioms either
#print axioms seen
#print axioms angle_norm
#print axioms angle_add
#print axioms between_norm
#print axioms pair_held
#print axioms pair_norm
#print axioms two
end Unfolds
