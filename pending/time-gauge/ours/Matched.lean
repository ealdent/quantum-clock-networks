import Unfolds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **Comparing two clocks makes them agree.** `Unfolds` starts from clocks that agree in a state that never changes. This page shows that the agreement need not be assumed. Take any state that never changes, and two clocks that run by the same law. They may know nothing of each other. How far one is ahead of the other does not change by the law, so it can be asked in a universe without time. After it has been asked, the state still never changes, and the two clocks agree. So a history with a law comes out of it. -/
namespace Matched
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Two clocks that run by the same law.** Nothing is said about a state, and nothing about agreement.

* `full`: the hand `a` can be set back from every position. This holds for a perfect clock and also for a clock with a lowest energy.
* `apart`, `free`: the two clocks do not disturb each other.
* `first`, `second`: the law turns both hands at the rate `ω`. -/
structure Two (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (ω : ℝ) : Prop where
  full : a * adjoint a = 1
  small : ‖b‖ ≤ 1
  apart : a * b = b * a
  free : adjoint a * b = b * adjoint a
  first : ∀ t v, a (U t v) = turn (ω * t) • U t (a v)
  second : ∀ t v, b (U t v) = turn (ω * t) • U t (b v)
  runs : ω ≠ 0

/-- How far the second clock is ahead of the first. -/
noncomputable def ahead (a b : V →L[ℂ] V) : V →L[ℂ] V := adjoint a * b

/-- What is left of the state `Φ` when the two clocks are compared with a dial of `L` marks and the second one is found ahead by `w`. The square of its length is the chance for this. -/
noncomputable def left (a b : V →L[ℂ] V) (L : ℕ) (w : ℂ) (Φ : V) : V := (((√L)⁻¹ : ℝ) : ℂ) • ask (ahead a b) L w Φ

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {a b : V →L[ℂ] V} {ω : ℝ} {Φ : V} {L : ℕ} {w : ℂ}

/-- An even turn, made several times. -/
theorem turn_steps {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U : ℝ → V ≃ₗᵢ[ℂ] V} {c : V →L[ℂ] V} {α : ℝ} (ticks : ∀ t v, c (U t v) = turn (α * t) • U t (c v)) (n : ℕ) (t : ℝ) (v : V) : (c ^ n) (U t v) = turn (n * α * t) • U t ((c ^ n) v) := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, ticks, smul_smul, ContinuousLinearMap.mul_apply, ← turn_add]
    congr 2
    push_cast
    ring

/-- **The clocks need not have the same rate.** Let the law turn the hand `a` at the rate `α` and the hand `b` at the rate `β`. If `q` steps of the first take as long as `p` steps of the second, then these steps are two clocks of one rate, and everything on this page holds for them. The common hand goes round `q` times while the hand `a` goes round once, so it shows the time within one of its own rounds. -/
theorem geared {α β : ℝ} {p q : ℕ} (full : a * adjoint a = 1) (small : ‖b‖ ≤ 1) (apart : a * b = b * a) (free : adjoint a * b = b * adjoint a) (first : ∀ t v, a (U t v) = turn (α * t) • U t (a v)) (second : ∀ t v, b (U t v) = turn (β * t) • U t (b v)) (same : q * α = p * β) (runs : q * α ≠ 0) : Two U (a ^ q) (b ^ p) (q * α) where
  full := by
    have star : ∀ n : ℕ, adjoint (a ^ n) = adjoint a ^ n := fun n => star_pow a n
    rw [star]
    clear same runs
    induction q with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, full, one_mul, ih]
  small := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact Foretold.pow_small (fun v => (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)) p v
  apart := (Commute.pow_pow (show Commute a b from apart) q p).eq
  free := by
    have star : adjoint (a ^ q) = adjoint a ^ q := star_pow a q
    rw [star]
    exact (Commute.pow_pow (show Commute (adjoint a) b from free) q p).eq
  first t v := turn_steps first q t v
  second t v := by rw [same]; exact turn_steps second p t v
  runs := runs

section two
variable (h : Two U a b ω)
include h

theorem Two.back (v : V) : ‖adjoint a v‖ = ‖v‖ := by
  have e : ⟪adjoint a v, adjoint a v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, h.full, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖adjoint a v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

theorem Two.a_small : ‖a‖ ≤ 1 := by
  rw [← (adjoint (𝕜 := ℂ) (E := V) (F := V)).norm_map a]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [h.back, one_mul]

theorem Two.a_le (v : V) : ‖a v‖ ≤ ‖v‖ := (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.a_small)

theorem Two.b_le (v : V) : ‖b v‖ ≤ ‖v‖ := (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.small)

theorem Two.ahead_norm (v : V) : ‖ahead a b v‖ = ‖b v‖ := h.back _

theorem Two.ahead_le (v : V) : ‖ahead a b v‖ ≤ ‖v‖ := (h.ahead_norm v).trans_le (h.b_le v)

theorem Two.ahead_small : ‖ahead a b‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact h.ahead_le v

/-- The first hand, turned by as much as the second one is ahead, is the second hand. -/
theorem Two.reach : a * ahead a b = b := by rw [ahead, ← mul_assoc, h.full, one_mul]

theorem Two.com : Commute b (ahead a b) := by
  show b * (adjoint a * b) = adjoint a * b * b
  rw [← mul_assoc, ← h.free]

/-- The law turns the first hand back as evenly as it turns it on. -/
theorem Two.back_ticks (t : ℝ) (v : V) : adjoint a (U t v) = conj (turn (ω * t)) • U t (adjoint a v) := by
  refine ext_inner_left ℂ fun x => ?_
  have k := h.first t ((U t).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at k
  rw [adjoint_inner_right, k, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map]
  congr 1
  rw [← adjoint_inner_right, ← LinearIsometryEquiv.inner_map_map (U t), LinearIsometryEquiv.apply_symm_apply]

/-- **How far one clock is ahead of the other does not change by the law.** So this can be asked in a universe without time. -/
theorem Two.steady (t : ℝ) (v : V) : ahead a b (U t v) = U t (ahead a b v) := by
  have uu : turn (ω * t) * conj (turn (ω * t)) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  simp only [ahead, ContinuousLinearMap.mul_apply]
  rw [h.second, map_smul, h.back_ticks, smul_smul, uu, one_smul]

theorem Two.steady_pow (t : ℝ) (l : ℕ) (v : V) : (ahead a b ^ l) (U t v) = U t ((ahead a b ^ l) v) := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, h.steady, ContinuousLinearMap.mul_apply]

/-- **After the comparison the state still never changes.** -/
theorem Two.rest (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (L : ℕ) (w : ℂ) (t : ℝ) : ∃ p : ℂ, U t (left a b L w Φ) = p • left a b L w Φ := by
  obtain ⟨p, hp⟩ := rest t
  refine ⟨p, ?_⟩
  have e : ∀ l : ℕ, U t ((ahead a b ^ l) Φ) = p • (ahead a b ^ l) Φ := fun l => by rw [← h.steady_pow, hp, map_smul]
  simp only [left, ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum, e]
  simp only [smul_comm _ p, ← Finset.smul_sum]

/-- **After the comparison the clocks agree.** The two hands do the same to what is left, up to `2 / L`, if the second is turned back by what it was found ahead. -/
theorem Two.agrees (hL : L ≠ 0) (one : ‖Φ‖ = 1) (hw : ‖w‖ = 1) : ‖b (left a b L w Φ) - w • a (left a b L w Φ)‖ ≤ 2 / L := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have ww : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  set u := ahead a b with hu
  have s : u (∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) Φ) - w • ∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) Φ = w • (conj w ^ L • (u ^ L) Φ - Φ) := by
    have g := Finset.sum_range_succ (fun l => conj w ^ l • (u ^ l) Φ) L
    have g' := Finset.sum_range_succ' (fun l => conj w ^ l • (u ^ l) Φ) L
    rw [g] at g'
    simp only [pow_zero, one_smul, ContinuousLinearMap.one_apply] at g'
    have m : u (∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) Φ) = w • ∑ l ∈ Finset.range L, conj w ^ (l + 1) • (u ^ (l + 1)) Φ := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_smul, pow_succ' (conj w), ← mul_assoc, ww, one_mul, pow_succ' u, ContinuousLinearMap.mul_apply]
    rw [m, ← smul_sub]
    refine congrArg _ ?_
    rw [sub_eq_sub_iff_add_eq_add, ← g', add_comm]
  have e : left a b L w Φ = ((L : ℝ)⁻¹ : ℂ) • ∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) Φ := by
    rw [left, ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt L0.le, Complex.ofReal_inv]
    rfl
  have r : ∀ x : V, b x - w • a x = a (u x - w • x) := fun x => by
    rw [map_sub, map_smul, ← ContinuousLinearMap.mul_apply, hu, h.reach]
  rw [r]
  refine (h.a_le _).trans ?_
  rw [e, map_smul, smul_comm w, ← smul_sub, s, norm_smul, norm_smul, hw, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg L0.le, inv_mul_eq_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, RCLike.norm_conj, hw, one_pow, one_mul, one]
  have := Foretold.pow_small h.ahead_le L Φ
  rw [one] at this
  linarith

/-- The mean square of the disagreement after the comparison, over all outcomes with their chances, is at most `4 / L`. -/
theorem Two.average (hL : L ≠ 0) (one : ‖Φ‖ = 1) : ∑ k : Fin L, ‖b (left a b L (mark L ^ (k : ℕ)) Φ) - mark L ^ (k : ℕ) • a (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 ≤ 4 / L := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  refine (Finset.sum_le_sum fun k _ => (?_ : _ ≤ (2 / (L : ℝ)) ^ 2)).trans_eq ?_
  · gcongr
    exact h.agrees hL one (by rw [norm_pow, mark_norm, one_pow])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num

end two

/-- What is left after all outcomes together, seen by an operator. -/
theorem left_sum (hL : L ≠ 0) (B : V →L[ℂ] V) (v : V) : ∑ k : Fin L, ⟪left a b L (mark L ^ (k : ℕ)) v, B (left a b L (mark L ^ (k : ℕ)) v)⟫_ℂ = (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ⟪(ahead a b ^ l) v, B ((ahead a b ^ l) v)⟫_ℂ := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [← asks hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [left, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt L0.le, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem left_sq (hL : L ≠ 0) (C : V →L[ℂ] V) (com : Commute C (ahead a b)) (v : V) : ∑ k : Fin L, ‖C (left a b L (mark L ^ (k : ℕ)) v)‖ ^ 2 = (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, ‖(ahead a b ^ l) (C v)‖ ^ 2 := by
  have p : ∀ k : ℕ, C (left a b L (mark L ^ k) v) = left a b L (mark L ^ k) (C v) := fun k => by
    simp only [left, ask, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_))
    rw [← ContinuousLinearMap.mul_apply, (com.pow_right l).eq, ContinuousLinearMap.mul_apply]
  have e := left_sum (a := a) (b := b) hL 1 (C v)
  simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at e
  simp only [p]
  have e' : ((∑ k : Fin L, ‖left a b L (mark L ^ (k : ℕ)) (C v)‖ ^ 2 : ℝ) : ℂ) = (((L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, ‖(ahead a b ^ l) (C v)‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact e
  exact Complex.ofReal_inj.mp e'



section chances
variable {K : ℕ} (h : Two U a b ω)
include h

theorem Two.ahead_pow (l : ℕ) (v : V) : ‖(ahead a b ^ l) v‖ = ‖(b ^ l) v‖ := by
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, h.ahead_norm, ← ContinuousLinearMap.mul_apply, (h.com.pow_right l).eq, ContinuousLinearMap.mul_apply, ih, pow_succ, ContinuousLinearMap.mul_apply]

theorem Two.reach_pow (m d : ℕ) : a ^ m * ahead a b ^ (m + d) = ahead a b ^ d * b ^ m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, show m + 1 + d = m + (d + 1) by omega, ih (d + 1), pow_succ' (ahead a b), ← mul_assoc, ← mul_assoc, h.reach, mul_assoc, ← mul_assoc, (h.com.pow_right d).eq, mul_assoc, ← pow_succ']

theorem Two.high (l : ℕ) {n : ℕ} (ln : l ≤ n) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(b ^ n) Φ‖ ^ 2) : 1 - ε ^ 2 ≤ ‖(b ^ l) Φ‖ ^ 2 := by
  refine high.trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ln
  rw [add_comm, pow_add, ContinuousLinearMap.mul_apply]
  gcongr
  exact Foretold.pow_small h.b_le d _

/-- **The chances of all outcomes.** They add up to at most one, and to one if the second clock always shows something. -/
theorem Two.sum_le (hL : L ≠ 0) (one : ‖Φ‖ = 1) : ∑ k : Fin L, ‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 ≤ 1 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have e := left_sq (a := a) (b := b) hL 1 (Commute.one_left _) Φ
  simp only [ContinuousLinearMap.one_apply] at e
  rw [e, inv_mul_le_iff₀ L0, mul_one]
  refine (Finset.sum_le_sum fun l _ => (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)
  rw [h.ahead_pow]
  exact pow_le_one₀ (norm_nonneg _) ((Foretold.pow_small h.b_le l Φ).trans_eq one)

/-- The second clock still shows something after the comparison, on average over the outcomes. -/
theorem Two.second_clear (hL : L ≠ 0) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(b ^ (L + K)) Φ‖ ^ 2) {m : ℕ} (mK : m ≤ K) : 1 - ε ^ 2 ≤ ∑ k : Fin L, ‖(b ^ m) (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [left_sq hL (b ^ m) (h.com.pow_left m), le_inv_mul_iff₀ L0]
  refine (Eq.trans_le ?_ (Finset.sum_le_sum fun l hl => (?_ : 1 - ε ^ 2 ≤ _)))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [h.ahead_pow, ← ContinuousLinearMap.mul_apply, ← pow_add]
    exact h.high _ (by have := Finset.mem_range.mp hl; omega) high

/-- So does the first clock, up to `K / L`, even if it stood at its lowest energy before. -/
theorem Two.first_clear (hL : L ≠ 0) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(b ^ (L + K)) Φ‖ ^ 2) {m : ℕ} (mK : m ≤ K) : 1 - ε ^ 2 - K / L ≤ ∑ k : Fin L, ‖(a ^ m) (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have mK' : (m : ℝ) ≤ K := by exact_mod_cast mK
  have e := left_sum (a := a) (b := b) hL (adjoint (a ^ m) * a ^ m) Φ
  simp only [ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K] at e
  have e' : ((∑ k : Fin L, ‖(a ^ m) (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 : ℝ) : ℂ) = (((L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, ‖(a ^ m) ((ahead a b ^ l) Φ)‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact e
  rw [Complex.ofReal_inj.mp e', le_inv_mul_iff₀ L0]
  have each : ∀ l ∈ Finset.range L, (if m ≤ l then 1 - ε ^ 2 else 0) ≤ ‖(a ^ m) ((ahead a b ^ l) Φ)‖ ^ 2 := fun l hl => by
    split_ifs with ml
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ml
      rw [← ContinuousLinearMap.mul_apply, h.reach_pow, ContinuousLinearMap.mul_apply, h.ahead_pow, ← ContinuousLinearMap.mul_apply, ← pow_add]
      exact h.high _ (by have := Finset.mem_range.mp hl; omega) high
    · positivity
  refine le_trans ?_ (Finset.sum_le_sum each)
  rcases le_total (1 - ε ^ 2) 0 with neg | pos
  · have s : (L : ℝ) * (1 - ε ^ 2) ≤ ∑ l ∈ Finset.range L, (if m ≤ l then 1 - ε ^ 2 else 0) := by
      refine Eq.trans_le ?_ (Finset.sum_le_sum fun l _ => (?_ : 1 - ε ^ 2 ≤ _))
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · split_ifs
        · exact le_rfl
        · exact neg
    exact (mul_le_mul_of_nonneg_left (by linarith [div_nonneg (m0.trans mK') L0.le]) L0.le).trans s
  · have s : ∑ l ∈ Finset.range L, ((1 - ε ^ 2) - if l < m then 1 else 0) ≤ ∑ l ∈ Finset.range L, (if m ≤ l then 1 - ε ^ 2 else 0) := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases ml : m ≤ l
      · rw [if_pos ml, if_neg (by omega), sub_zero]
      · rw [if_neg ml, if_pos (by omega)]
        linarith [sq_nonneg ε]
    refine le_trans ?_ s
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_boole]
    have c : ((Finset.filter (fun l => l < m) (Finset.range L)).card : ℝ) ≤ m := by
      have : (Finset.filter (fun l => l < m) (Finset.range L)).card ≤ (Finset.range m).card := Finset.card_le_card fun l hl => by
        rw [Finset.mem_filter] at hl
        exact Finset.mem_range.mpr hl.2
      rw [Finset.card_range] at this
      exact_mod_cast this
    have : (L : ℝ) * (1 - ε ^ 2 - K / L) = L * (1 - ε ^ 2) - K := by field_simp
    rw [this]
    linarith

end chances

/-- What an outcome `χ` has to satisfy so that the clocks in it are good ones: the disagreement `2 / L` is small compared with its length, and both hands still show something. -/
structure Good (a b : V →L[ℂ] V) (L K : ℕ) (δ ε : ℝ) (χ : V) : Prop where
  close : 2 / L ≤ δ * ‖χ‖
  first : (1 - ε ^ 2) * ‖χ‖ ^ 2 ≤ ‖(a ^ (K - 1)) χ‖ ^ 2
  second : (1 - ε ^ 2) * ‖χ‖ ^ 2 ≤ ‖(b ^ (K - 1)) χ‖ ^ 2

/-- The two clocks after the comparison. The second is set back by what it was found ahead. -/
noncomputable def both (a b : V →L[ℂ] V) (w : ℂ) (i : Bool) : V →L[ℂ] V := if i then conj w • b else a

/-- The state after the comparison, brought back to the length one. -/
noncomputable def found (a b : V →L[ℂ] V) (L : ℕ) (w : ℂ) (Φ : V) : V := ((‖left a b L w Φ‖⁻¹ : ℝ) : ℂ) • left a b L w Φ

section lasting
variable (h : Two U a b ω)
include h

/-- **Clocks that agree once agree always.** The law does not change by how much two hands miss each other. This holds in every state `v`, also in a universe that changes. -/
theorem Two.stays (w : ℂ) (t : ℝ) (v : V) : ‖b (U t v) - w • a (U t v)‖ = ‖b v - w • a v‖ := by
  rw [h.second, h.first, smul_comm w, ← smul_sub, norm_smul, turn_norm, one_mul, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **A comparison with a third clock does not spoil the agreement of the first two**, on average over its outcomes. The first clock is taken as perfect: its hand can be turned on and back without loss. So any number of clocks can be set one after the other. -/
theorem Two.lasting {c : V →L[ℂ] V} (h' : Two U a c ω) (whole : adjoint a * a = 1) (bc : b * c = c * b) (hL : L ≠ 0) (w : ℂ) (v : V) :
    ∑ k : Fin L, ‖b (left a c L (mark L ^ (k : ℕ)) v) - w • a (left a c L (mark L ^ (k : ℕ)) v)‖ ^ 2 ≤ ‖b v - w • a v‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have com : Commute (b - w • a) (ahead a c) := by
    refine Commute.sub_left ?_ (Commute.smul_left ?_ w)
    · show b * (adjoint a * c) = adjoint a * c * b
      rw [← mul_assoc, ← h.free, mul_assoc, bc, mul_assoc]
    · show a * (adjoint a * c) = adjoint a * c * a
      rw [← mul_assoc, h.full, one_mul, mul_assoc, ← h'.apart, ← mul_assoc, whole, one_mul]
  have e := left_sq (a := a) (b := c) hL (b - w • a) com v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply] at e
  rw [e, inv_mul_le_iff₀ L0]
  refine (Finset.sum_le_sum fun l _ => (?_ : _ ≤ ‖b v - w • a v‖ ^ 2)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  gcongr
  exact Foretold.pow_small h'.ahead_le l _

end lasting

section emerge
variable {K : ℕ} {δ ε ε' : ℝ} (h : Two U a b ω)
include h

/-- **Two clocks that have been compared are a crowd.** In the state that is left they agree, the law still does nothing to it, and it turns both hands. So everything in `Unfolds` holds, and a history with a law comes out. That the clocks agreed before is not used. -/
theorem Two.crowd (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) (hw : ‖w‖ = 1) (e0 : 0 ≤ ε) (good : Good a b L K δ ε (left a b L w Φ)) : Crowd U (both a b w) (found a b L w Φ) K ω δ ε := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have ww : conj w * w = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have cw : ‖conj w‖ = 1 := by rw [RCLike.norm_conj, hw]
  set χ := left a b L w Φ with hχ
  have x0 : 0 < ‖χ‖ := by
    rcases (norm_nonneg χ).eq_or_lt with z | z
    · have := good.close
      rw [← z, mul_zero] at this
      exact absurd this (not_le.mpr (by positivity))
    · exact z
  have n : ∀ C : V →L[ℂ] V, ‖C (found a b L w Φ)‖ = ‖χ‖⁻¹ * ‖C χ‖ := fun C => by
    rw [found, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
  have sq : ∀ C : V →L[ℂ] V, (1 - ε ^ 2) * ‖χ‖ ^ 2 ≤ ‖C χ‖ ^ 2 → 1 - ε ^ 2 ≤ ‖C (found a b L w Φ)‖ ^ 2 := fun C hC => by
    rw [n, mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
    exact hC
  have d : ‖a (found a b L w Φ) - conj w • b (found a b L w Φ)‖ ≤ δ := by
    have e : a - conj w • b = -(conj w • (b - w • a)) := by rw [smul_sub, smul_smul, ww, one_smul, neg_sub]
    have := n (a - conj w • b)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply] at this
    rw [this, e, ContinuousLinearMap.neg_apply, norm_neg, ContinuousLinearMap.smul_apply, norm_smul, cw, one_mul, inv_mul_le_iff₀ x0, mul_comm]
    exact (h.agrees hL one hw).trans good.close
  refine ⟨⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, e0⟩, fun t => ?_, fun t i v => ?_, h.runs⟩
  · have := n 1
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inv_mul_cancel₀ x0.ne'] at this
    exact this
  · cases i
    · exact h.a_small
    · simp only [both, if_true]
      rw [norm_smul, cw, one_mul]
      exact h.small
  · cases i <;> cases j <;> simp [both, h.apart]
  · have d0 : 0 ≤ δ := (norm_nonneg _).trans d
    cases i <;> cases j
    · simpa [both] using d0
    · simpa [both] using d
    · rw [norm_sub_rev]; simpa [both] using d
    · simpa [both] using d0
  · cases i
    · simpa [both] using sq _ good.first
    · simp only [both, if_true]
      rw [smul_pow, ContinuousLinearMap.smul_apply, norm_smul, norm_pow, cw, one_pow, one_mul]
      exact sq _ good.second
  · obtain ⟨p, hp⟩ := h.rest rest L w t
    exact ⟨p, by rw [found, map_smul, hp, smul_comm]⟩
  · cases i
    · simpa [both] using h.first t v
    · simp only [both, if_true, ContinuousLinearMap.smul_apply]
      rw [h.second, map_smul, smul_comm]

open Classical in
/-- **Nearly every comparison leaves good clocks.** The chance of all outcomes in which the clocks agree up to `δ` and still show something is nearly one, if the comparison has many marks `L`. The state may be any state in which the energy of the second clock is not among the `L + K` lowest steps, except with the chance `ε ^ 2`. For a perfect clock `ε = 0`. -/
theorem Two.often (one : ‖Φ‖ = 1) (hL : L ≠ 0) (d0 : 0 < δ) (e0 : 0 < ε') (high : 1 - ε ^ 2 ≤ ‖(b ^ (L + K)) Φ‖ ^ 2) :
    1 - ε ^ 2 - 4 / (L * δ ^ 2) - (2 * ε ^ 2 + K / L) / ε' ^ 2 ≤ ∑ k : Fin L, if Good a b L K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) then ‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 else 0 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have x1 := h.sum_le hL one
  have x0 := h.second_clear hL high (Nat.zero_le K)
  have xb := h.second_clear hL high (Nat.sub_le K 1)
  have xa := h.first_clear hL high (Nat.sub_le K 1)
  simp only [pow_zero, ContinuousLinearMap.one_apply] at x0
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  have ale : ∀ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2 ≤ ‖χ k‖ ^ 2 := fun k => by
    gcongr
    exact Foretold.pow_small h.a_le _ _
  have ble : ∀ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2 ≤ ‖χ k‖ ^ 2 := fun k => by
    gcongr
    exact Foretold.pow_small h.b_le _ _
  have each : ∀ k, ‖χ k‖ ^ 2 - 4 / (L ^ 2 * δ ^ 2) - (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ if Good a b L K δ ε' (χ k) then ‖χ k‖ ^ 2 else 0 := fun k => by
    have p1 : 0 ≤ 4 / ((L : ℝ) ^ 2 * δ ^ 2) := by positivity
    have p2 : 0 ≤ (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr (ale k)) (by positivity)
    have p3 : 0 ≤ (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr (ble k)) (by positivity)
    split_ifs with g
    · linarith
    · by_cases c1 : 2 / L ≤ δ * ‖χ k‖
      · by_cases c2 : (1 - ε' ^ 2) * ‖χ k‖ ^ 2 ≤ ‖(a ^ (K - 1)) (χ k)‖ ^ 2
        · have c3 : ¬ (1 - ε' ^ 2) * ‖χ k‖ ^ 2 ≤ ‖(b ^ (K - 1)) (χ k)‖ ^ 2 := fun c3 => g ⟨c1, c2, c3⟩
          have : ‖χ k‖ ^ 2 ≤ (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            push_neg at c3
            linarith
          linarith
        · have : ‖χ k‖ ^ 2 ≤ (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            push_neg at c2
            linarith
          linarith
      · have : ‖χ k‖ ^ 2 ≤ 4 / (L ^ 2 * δ ^ 2) := by
          push_neg at c1
          have q : (δ * ‖χ k‖) ^ 2 ≤ (2 / L) ^ 2 := by gcongr
          rw [le_div_iff₀ (by positivity)]
          rw [mul_pow, div_pow, le_div_iff₀ (by positivity)] at q
          linarith
        linarith
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => each k)
  have split : ∑ k : Fin L, (‖χ k‖ ^ 2 - 4 / (L ^ 2 * δ ^ 2) - (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2) = ∑ k, ‖χ k‖ ^ 2 - L * (4 / (L ^ 2 * δ ^ 2)) - (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [split]
  have e4 : (L : ℝ) * (4 / (L ^ 2 * δ ^ 2)) = 4 / (L * δ ^ 2) := by field_simp
  have ea : (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ (ε ^ 2 + K / L) / ε' ^ 2 := by
    gcongr
    linarith
  have eb : (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ ε ^ 2 / ε' ^ 2 := by
    gcongr
    linarith
  have es : (2 * ε ^ 2 + K / L) / ε' ^ 2 = (ε ^ 2 + K / L) / ε' ^ 2 + ε ^ 2 / ε' ^ 2 := by ring
  rw [e4, es]
  linarith

/-- **Nobody else can tell that the clocks have been compared.** Whatever leaves the difference of the two clocks alone sees the same before and after, up to `ε`. -/
theorem Two.unseen (one : ‖Φ‖ = 1) (hL : L ≠ 0) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(b ^ (L + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (apart : B * ahead a b = ahead a b * B) :
    ‖∑ k : Fin L, ⟪left a b L (mark L ^ (k : ℕ)) Φ, B (left a b L (mark L ^ (k : ℕ)) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ ε * ‖B‖ := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have Lc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have e : (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ⟪(ahead a b ^ l) Φ, B ((ahead a b ^ l) Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, (⟪(ahead a b ^ l) Φ, (ahead a b ^ l) (B Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ) := by
    have c : ∀ l : ℕ, B ((ahead a b ^ l) Φ) = (ahead a b ^ l) (B Φ) := fun l => by
      rw [← ContinuousLinearMap.mul_apply, ((show Commute B (ahead a b) from apart).pow_right l).eq, ContinuousLinearMap.mul_apply]
    simp only [c]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ Lc]
  rw [left_sum hL, e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ L0]
  refine (norm_sum_le_of_le _ fun l hl => (?_ : _ ≤ ε * ‖B‖)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  refine (keeps (C := ahead a b ^ l) (fun v => Foretold.pow_small h.ahead_le l v) e0 one ?_ (B Φ)).trans ?_
  · rw [h.ahead_pow]
    exact h.high l (by have := Finset.mem_range.mp hl; omega) high
  · gcongr
    simpa [one] using B.le_opNorm Φ

open Classical in
/-- **Every state that never changes and has two clocks in it is a mixture of histories.** The two clocks run by one law and do not disturb each other. That they agree is not assumed. Compare them with `L` marks. For every outcome that is `Good`, and nearly all are (`Two.often`), what is left is a history `told` with the law, in which both clocks show the time (`Two.crowd`, `Unfolds.Crowd.history`). Everything that leaves the second clock and the difference of the two clocks alone sees the first state `Φ` as the mixture of these histories: it shows in `Φ` the average over the outcomes and over all times. The error goes to zero if the marks `L` are many, the wanted errors `δ` and `ε'` are small, and the second clock always shows something (`ε = 0`). -/
theorem Two.time {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hL : L ≠ 0) (d0 : 0 < δ) (e0 : 0 ≤ ε) (e1 : 0 < ε') (fits : (K - 1) * δ + ε' ≤ 1 / 2) (high : 1 - ε ^ 2 ≤ ‖(b ^ (L + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (alone : B * b = b * B) (apart : B * ahead a b = ahead a b * B) :
    ‖(∑ k : Fin L, if Good a b L K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) then ((‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0) - ⟪Φ, B Φ⟫_ℂ‖ ≤ (ε + ε ^ 2 + 4 / (L * δ ^ 2) + (2 * ε ^ 2 + K / L) / ε' ^ 2 + 4 * ((K - 1) * δ + ε')) * ‖B‖ := by
  have often := h.often (K := K) one hL d0 e1 high
  have unseen := h.unseen one hL e0 high apart
  have all := h.sum_le hL one
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  set f := 4 * (((K : ℝ) - 1) * δ + ε') with hf
  have f0 : 0 ≤ f := by
    have : 0 ≤ ((K : ℝ) - 1) * δ := mul_nonneg (by linarith) d0.le
    rw [hf]; linarith
  set P : Fin L → Prop := fun k => Good a b L K δ ε' (χ k) with hP
  set G : Fin L → ℂ := fun k => if P k then ((‖χ k‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0 with hG
  have each : ∀ k, ‖G k - ⟪χ k, B (χ k)⟫_ℂ‖ ≤ (f * ‖χ k‖ ^ 2 + (‖χ k‖ ^ 2 - if P k then ‖χ k‖ ^ 2 else 0)) * ‖B‖ := fun k => by
    by_cases g : P k
    · have w1 : ‖mark L ^ (k : ℕ)‖ = 1 := by rw [norm_pow, mark_norm, one_pow]
      have hist := ((h.crowd one rest hL w1 e1.le g).history round hK fits).2.2 true B (by
        simp only [both, if_true]
        rw [mul_smul_comm, alone, smul_mul_assoc])
      have x0 : ‖χ k‖ ≠ 0 := fun z => by
        have := g.close
        rw [z, mul_zero] at this
        exact absurd this (not_le.mpr (by have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
                                          positivity))
      have e : ⟪χ k, B (χ k)⟫_ℂ = ((‖χ k‖ ^ 2 : ℝ) : ℂ) * ⟪found a b L (mark L ^ (k : ℕ)) Φ, B (found a b L (mark L ^ (k : ℕ)) Φ)⟫_ℂ := by
        have y0 : ((‖χ k‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x0
        rw [found, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_pow]
        change _ = ((‖χ k‖ : ℝ) : ℂ) ^ 2 * (((‖χ k‖ : ℝ) : ℂ)⁻¹ * (((‖χ k‖ : ℝ) : ℂ)⁻¹ * ⟪χ k, B (χ k)⟫_ℂ))
        field_simp
      rw [hG]
      simp only [if_pos g]
      rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), sub_self, add_zero, mul_comm f, mul_assoc]
      gcongr
    · rw [hG]
      simp only [if_neg g]
      rw [zero_sub, norm_neg, sub_zero]
      have i : ‖⟪χ k, B (χ k)⟫_ℂ‖ ≤ ‖χ k‖ ^ 2 * ‖B‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        nlinarith [B.le_opNorm (χ k), norm_nonneg (χ k)]
      refine i.trans ?_
      gcongr
      nlinarith [sq_nonneg ‖χ k‖]
  have s : ∑ k, G k - ⟪Φ, B Φ⟫_ℂ = ∑ k, (G k - ⟪χ k, B (χ k)⟫_ℂ) + (∑ k, ⟪χ k, B (χ k)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ) := by rw [Finset.sum_sub_distrib]; ring
  rw [s]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun k _ => each k) unseen).trans ?_)
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have fx : f * ∑ k, ‖χ k‖ ^ 2 ≤ f := mul_le_of_le_one_right f0 all
  linarith

end emerge

section example_

/-- **There are such clocks that know nothing of each other.** Two perfect clocks and nothing else. Every angle of the one goes with every angle of the other, all with the same chance. -/
theorem two : Two (fun t : ℝ => Anyhow.go (Nochoice.idle (ℝ × ℝ) ℂ) (t, t)) (Nochoice.spun (angle false) (1 : ℂ →L[ℂ] ℂ)) (Nochoice.spun (angle true) (1 : ℂ →L[ℂ] ℂ)) 1 := by
  have cn : ∀ (i : Bool) (g : ℝ × ℝ), ‖conj (angle i g)‖ = 1 := fun i g => by rw [RCLike.norm_conj, angle_norm]
  have held : ∀ {q : ℝ × ℝ → ℂ}, (∀ g, ‖q g‖ = 1) → ∀ {f : ℝ × ℝ → ℂ}, Held f → Held fun g => q g • (1 : ℂ →L[ℂ] ℂ) (f g) := fun hq f hf => by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun g => by rw [norm_smul, hq, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
  have st : adjoint (1 : ℂ →L[ℂ] ℂ) = 1 := star_one _
  have swap : ∀ {q r : ℝ × ℝ → ℂ}, (∀ g, ‖q g‖ = 1) → (∀ g, ‖r g‖ = 1) → Nochoice.spun q (1 : ℂ →L[ℂ] ℂ) * Nochoice.spun r (1 : ℂ →L[ℂ] ℂ) = Nochoice.spun r (1 : ℂ →L[ℂ] ℂ) * Nochoice.spun q (1 : ℂ →L[ℂ] ℂ) := fun {q r} hq hr => agree fun f hf => by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Nochoice.spun_as hr _ hf, Nochoice.spun_as hq _ (held hr hf), Nochoice.spun_as hq _ hf, Nochoice.spun_as hr _ (held hq hf)]
    refine congrArg as (funext fun g => ?_)
    simp only [ContinuousLinearMap.one_apply]
    rw [smul_comm]
  have ticks : ∀ (i : Bool) (t : ℝ) (v : World (ℝ × ℝ) ℂ), Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) (Anyhow.go (Nochoice.idle (ℝ × ℝ) ℂ) (t, t) v) = turn (1 * t) • Anyhow.go (Nochoice.idle (ℝ × ℝ) ℂ) (t, t) (Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ) v) := fun i t v => by
    rw [Nochoice.spun_turns (angle_norm i) (angle_add i), one_mul]
    congr 1
    cases i <;> simp [angle]
  refine ⟨?_, ?_, swap (angle_norm _) (angle_norm _), ?_, ticks false, ticks true, one_ne_zero⟩
  · rw [Nochoice.spun_star (angle_norm _), st]
    refine agree fun f hf => ?_
    rw [ContinuousLinearMap.mul_apply, Nochoice.spun_as (cn _) _ hf, Nochoice.spun_as (angle_norm _) _ (held (cn _) hf)]
    refine congrArg as (funext fun g => ?_)
    simp only [ContinuousLinearMap.one_apply]
    rw [smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, angle_norm]
    simp
  · exact (Nochoice.spun_small (angle_norm _) _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
  · rw [Nochoice.spun_star (angle_norm _), st]
    exact swap (cn _) (angle_norm _)

/-- The state in which the two clocks know nothing of each other. -/
noncomputable def strange : World (ℝ × ℝ) ℂ := as fun _ => 1

/-- **It never changes, and in it the two hands are at right angles**: they do not agree at all. The second clock always shows something. So `Two.time` holds for it without any agreement: comparing the clocks makes one time that both of them show. -/
theorem strange_rest : ‖strange‖ = 1 ∧ (∀ t : ℝ, ∃ p : ℂ, Anyhow.go (Nochoice.idle (ℝ × ℝ) ℂ) (t, t) strange = p • strange) ∧
    ⟪Nochoice.spun (angle false) (1 : ℂ →L[ℂ] ℂ) strange, Nochoice.spun (angle true) (1 : ℂ →L[ℂ] ℂ) strange⟫_ℂ = 0 ∧ ∀ n : ℕ, ‖(Nochoice.spun (angle true) (1 : ℂ →L[ℂ] ℂ) ^ n) strange‖ = 1 := by
  have h1 : Held fun _ : ℝ × ℝ => (1 : ℂ) := ⟨1, fun _ => by simp⟩
  have ha : ∀ i, Held fun g : ℝ × ℝ => angle i g • (1 : ℂ →L[ℂ] ℂ) (1 : ℂ) := fun i => ⟨1, fun g => by simp [angle_norm]⟩
  refine ⟨as_norm fun _ => by simp, fun t => ⟨1, ?_⟩, ?_, fun n => ?_⟩
  · rw [one_smul, strange, Anyhow.go_as _ _ h1]
    rfl
  · rw [strange, Nochoice.spun_as (angle_norm _) _ h1, Nochoice.spun_as (angle_norm _) _ h1, as_inner (ha _) (ha _)]
    refine overall_turning (c := -1) (s := (Real.pi, 0)) ((ha _).inner (ha _)) (by norm_num) fun g => ?_
    have e1 : angle true (g + (Real.pi, 0)) = -angle true g := by
      rw [angle_add]
      simp only [angle, if_true]
      rw [turn, turn, Complex.exp_pi_mul_I, mul_neg_one]
    have e2 : angle false (g + (Real.pi, 0)) = angle false g := by simp [angle]
    rw [e1, e2, neg_smul, inner_neg_right, neg_one_mul]
  · have p : ∀ n : ℕ, (Nochoice.spun (angle true) (1 : ℂ →L[ℂ] ℂ) ^ n) strange = as fun g => angle true g ^ n := fun n => by
      induction n with
      | zero => simp [strange]
      | succ n ih =>
        have hn : Held fun g : ℝ × ℝ => angle true g ^ n := ⟨1, fun g => by rw [norm_pow, angle_norm, one_pow]⟩
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, Nochoice.spun_as (angle_norm _) _ hn]
        refine congrArg as (funext fun g => ?_)
        rw [ContinuousLinearMap.one_apply, smul_eq_mul, pow_succ']
    rw [p]
    exact as_norm fun g => by rw [norm_pow, angle_norm, one_pow]

end example_

#print axioms turn_steps
#print axioms geared
#print axioms Two.back
#print axioms Two.a_small
#print axioms Two.a_le
#print axioms Two.b_le
#print axioms Two.ahead_norm
#print axioms Two.ahead_le
#print axioms Two.ahead_small
#print axioms Two.reach
#print axioms Two.com
#print axioms Two.back_ticks
#print axioms Two.steady
#print axioms Two.steady_pow
#print axioms Two.rest
#print axioms Two.agrees
#print axioms Two.average
#print axioms left_sum
#print axioms left_sq
#print axioms Two.ahead_pow
#print axioms Two.reach_pow
#print axioms Two.high
#print axioms Two.sum_le
#print axioms Two.second_clear
#print axioms Two.first_clear
#print axioms Two.stays
#print axioms Two.lasting
#print axioms Two.crowd
#print axioms Two.often
#print axioms Two.unseen
#print axioms Two.time
#print axioms two
#print axioms strange_rest
end Matched
