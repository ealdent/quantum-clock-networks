import Unfolds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- **Comparing two clocks makes them agree.** `Unfolds` starts from clocks that agree in a state that never changes. This page shows that the agreement need not be assumed. Take any state that never changes, and two clocks that run by the same law. They may know nothing of each other. How far one is ahead of the other does not change by the law, so it can be asked in a universe without time. After it has been asked, the state still never changes, and the two clocks agree. So a history with a law comes out of it. -/
namespace Matched
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Two clocks that do not disturb each other.** `a` and `b` are their hands. Nothing is said about a law, a state, or agreement.

* `short`, `small`: a hand has at most the length one. It may show nothing in some states.
* `apart`, `free`: the two clocks do not disturb each other. -/
structure Pair (a b : V →L[ℂ] V) : Prop where
  short : ‖a‖ ≤ 1
  small : ‖b‖ ≤ 1
  apart : a * b = b * a
  free : adjoint a * b = b * adjoint a

/-- **Two clocks that run by the same law.** The law `U` turns both hands at the rate `ω`. Nothing is said about a state, and nothing about agreement. -/
structure Two (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (ω : ℝ) : Prop extends Pair a b where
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
theorem geared {α β : ℝ} {p q : ℕ} (short : ‖a‖ ≤ 1) (small : ‖b‖ ≤ 1) (apart : a * b = b * a) (free : adjoint a * b = b * adjoint a) (first : ∀ t v, a (U t v) = turn (α * t) • U t (a v)) (second : ∀ t v, b (U t v) = turn (β * t) • U t (b v)) (same : q * α = p * β) (runs : q * α ≠ 0) : Two U (a ^ q) (b ^ p) (q * α) where
  short := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact Foretold.pow_small (fun v => (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) short)) q v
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

section pair
variable (h : Pair a b)
include h

theorem Pair.back (v : V) : ‖adjoint a v‖ ≤ ‖v‖ := by
  refine ((adjoint a).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact h.short

theorem Pair.a_le (v : V) : ‖a v‖ ≤ ‖v‖ := (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.short)

theorem Pair.b_le (v : V) : ‖b v‖ ≤ ‖v‖ := (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.small)

theorem Pair.ahead_le (v : V) : ‖ahead a b v‖ ≤ ‖v‖ := (h.back _).trans (h.b_le v)

theorem Pair.ahead_small : ‖ahead a b‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact h.ahead_le v

omit h in
/-- If the first hand can be set back from every position, asking for the difference loses no more than the second hand does. This holds for a perfect clock and also for a clock with a lowest energy. -/
theorem ahead_norm (full : a * adjoint a = 1) (v : V) : ‖ahead a b v‖ = ‖b v‖ := by
  have e : ⟪adjoint a (b v), adjoint a (b v)⟫_ℂ = ⟪b v, b v⟫_ℂ := by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖adjoint a (b v)‖ ^ 2 = ‖b v‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

/-- What is lost if the first hand is turned back and on again. -/
theorem Pair.lost (v : V) : ‖v - a (adjoint a v)‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖adjoint a v‖ ^ 2 := by
  have e : RCLike.re ⟪v, a (adjoint a v)⟫_ℂ = ‖adjoint a v‖ ^ 2 := by
    rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have s := norm_sub_sq (𝕜 := ℂ) v (a (adjoint a v))
  rw [e] at s
  have := pow_le_pow_left₀ (norm_nonneg _) (h.a_le (adjoint a v)) 2
  linarith

theorem Pair.split (m : ℕ) : ahead a b ^ m = adjoint a ^ m * b ^ m := (show Commute (adjoint a) b from h.free).mul_pow m

theorem Pair.com : Commute b (ahead a b) := by
  show b * (adjoint a * b) = adjoint a * b * b
  rw [← mul_assoc, ← h.free]

end pair

section two
variable (h : Two U a b ω)
include h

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

end two

section agree
variable (h : Pair a b)
include h

/-- **After the comparison the clocks agree.** The two hands do the same to what is left, if the second is turned back by what it was found ahead. The first part of the error is `2 / L`. The second part is what is lost if the first hand is turned back and on again. It is zero if the hand can be set back from every position. -/
theorem Pair.agrees (hL : L ≠ 0) (one : ‖Φ‖ = 1) (hw : ‖w‖ = 1) : ‖b (left a b L w Φ) - w • a (left a b L w Φ)‖ ≤ 2 / L + ‖b (left a b L w Φ) - a (adjoint a (b (left a b L w Φ)))‖ := by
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
  have r : ∀ x : V, b x - w • a x = a (u x - w • x) + (b x - a (adjoint a (b x))) := fun x => by
    rw [map_sub, map_smul, hu, ahead, ContinuousLinearMap.mul_apply]
    abel
  rw [r]
  refine (norm_add_le _ _).trans (add_le_add ((h.a_le _).trans ?_) le_rfl)
  rw [e, map_smul, smul_comm w, ← smul_sub, s, norm_smul, norm_smul, hw, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg L0.le, inv_mul_eq_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, RCLike.norm_conj, hw, one_pow, one_mul, one]
  have := Foretold.pow_small h.ahead_le L Φ
  rw [one] at this
  linarith

end agree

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


/-- What an operator finds in all outcomes together. -/
theorem left_len (hL : L ≠ 0) (C : V →L[ℂ] V) (v : V) : ∑ k : Fin L, ‖C (left a b L (mark L ^ (k : ℕ)) v)‖ ^ 2 = (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, ‖C ((ahead a b ^ l) v)‖ ^ 2 := by
  have e := left_sum (a := a) (b := b) hL (adjoint C * C) v
  simp only [ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K] at e
  have e' : ((∑ k : Fin L, ‖C (left a b L (mark L ^ (k : ℕ)) v)‖ ^ 2 : ℝ) : ℂ) = (((L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, ‖C ((ahead a b ^ l) v)‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact e
  exact Complex.ofReal_inj.mp e'

section chances
variable {K : ℕ} (h : Pair a b)
include h

theorem Pair.ahead_pow (full : a * adjoint a = 1) (l : ℕ) (v : V) : ‖(ahead a b ^ l) v‖ = ‖(b ^ l) v‖ := by
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ahead_norm full, ← ContinuousLinearMap.mul_apply, (h.com.pow_right l).eq, ContinuousLinearMap.mul_apply, ih, pow_succ, ContinuousLinearMap.mul_apply]

theorem Pair.high {l n : ℕ} (ln : l ≤ n) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ n) Φ‖ ^ 2) : 1 - ε ^ 2 ≤ ‖(ahead a b ^ l) Φ‖ ^ 2 := by
  refine high.trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ln
  rw [add_comm, pow_add, ContinuousLinearMap.mul_apply]
  gcongr
  exact Foretold.pow_small h.ahead_le d _

/-- Turning the first hand back many times makes nothing longer. -/
theorem Pair.back_pow (m : ℕ) (v : V) : ‖(adjoint a ^ m) v‖ ≤ ‖v‖ := Foretold.pow_small h.back m v

/-- If the difference can still be asked `m + l` times, then after `l` times the second hand can still be read `m` times. -/
theorem Pair.second_high (m l : ℕ) : ‖(ahead a b ^ (m + l)) Φ‖ ≤ ‖(b ^ m) ((ahead a b ^ l) Φ)‖ := by
  rw [pow_add, h.split m, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  exact h.back_pow m _

/-- And the first hand as well, once it has been moved by the question. -/
theorem Pair.first_high (one : ‖Φ‖ = 1) (m l : ℕ) : 2 * ‖(ahead a b ^ (m + l)) Φ‖ ^ 2 - 1 ≤ ‖(a ^ m) ((ahead a b ^ (m + l)) Φ)‖ ^ 2 := by
  set y := (b ^ m) ((ahead a b ^ l) Φ) with hy
  have e : (ahead a b ^ (m + l)) Φ = (adjoint a ^ m) y := by rw [pow_add, h.split m, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  have y1 : ‖y‖ ≤ 1 := (Foretold.pow_small h.b_le m _).trans ((Foretold.pow_small h.ahead_le l Φ).trans_eq one)
  rw [e]
  set z := (adjoint a ^ m) y with hz
  have star : adjoint (a ^ m) = adjoint a ^ m := star_pow a m
  have i : ‖z‖ ^ 2 ≤ ‖(a ^ m) z‖ := by
    have k : ⟪y, (a ^ m) z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← adjoint_inner_left, star, ← hz, inner_self_eq_norm_sq_to_K]
      norm_cast
    have n := norm_inner_le_norm (𝕜 := ℂ) y ((a ^ m) z)
    rw [k, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at n
    exact n.trans (mul_le_of_le_one_left (norm_nonneg _) y1)
  have q := pow_le_pow_left₀ (sq_nonneg _) i 2
  nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]

/-- **The chances of all outcomes.** They add up to at most one. -/
theorem Pair.sum_le (hL : L ≠ 0) (one : ‖Φ‖ = 1) : ∑ k : Fin L, ‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 ≤ 1 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have e := left_sq (a := a) (b := b) hL 1 (Commute.one_left _) Φ
  simp only [ContinuousLinearMap.one_apply] at e
  rw [e, inv_mul_le_iff₀ L0, mul_one]
  refine (Finset.sum_le_sum fun l _ => (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)
  exact pow_le_one₀ (norm_nonneg _) ((Foretold.pow_small h.ahead_le l Φ).trans_eq one)

/-- The second clock still shows something after the comparison, on average over the outcomes. -/
theorem Pair.second_clear (hL : L ≠ 0) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {m : ℕ} (mK : m ≤ K) : 1 - ε ^ 2 ≤ ∑ k : Fin L, ‖(b ^ m) (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [left_sq hL (b ^ m) (h.com.pow_left m), le_inv_mul_iff₀ L0]
  refine (Eq.trans_le ?_ (Finset.sum_le_sum fun l hl => (?_ : 1 - ε ^ 2 ≤ _)))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have c : (ahead a b ^ l) ((b ^ m) Φ) = (b ^ m) ((ahead a b ^ l) Φ) := by
      rw [← ContinuousLinearMap.mul_apply, ← ((h.com.pow_left m).pow_right l).eq, ContinuousLinearMap.mul_apply]
    rw [c]
    refine (h.high (by have := Finset.mem_range.mp hl; omega : m + l ≤ L + K) high).trans ?_
    gcongr
    exact h.second_high m l

/-- So does the first clock, up to `K / L`, even if it stood at its lowest energy before. -/
theorem Pair.first_clear (one : ‖Φ‖ = 1) (hL : L ≠ 0) {ε : ℝ} (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {m : ℕ} (mK : m ≤ K) : 1 - 2 * ε ^ 2 - K / L ≤ ∑ k : Fin L, ‖(a ^ m) (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have mK' : (m : ℝ) ≤ K := by exact_mod_cast mK
  rw [left_len hL, le_inv_mul_iff₀ L0]
  have each : ∀ l ∈ Finset.range L, (1 - 2 * ε ^ 2) - (if l < m then 1 else 0) ≤ ‖(a ^ m) ((ahead a b ^ l) Φ)‖ ^ 2 := fun l hl => by
    split_ifs with ml
    · have := sq_nonneg ‖(a ^ m) ((ahead a b ^ l) Φ)‖
      linarith [sq_nonneg ε]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ml)
      have g := h.high (by have := Finset.mem_range.mp hl; omega : m + d ≤ L + K) high
      linarith [h.first_high one m d]
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_boole]
  have c : ((Finset.filter (fun l => l < m) (Finset.range L)).card : ℝ) ≤ m := by
    have : (Finset.filter (fun l => l < m) (Finset.range L)).card ≤ (Finset.range m).card := Finset.card_le_card fun l hl => by
      rw [Finset.mem_filter] at hl
      exact Finset.mem_range.mpr hl.2
    rw [Finset.card_range] at this
    exact_mod_cast this
  have : (L : ℝ) * (1 - 2 * ε ^ 2 - K / L) = L * (1 - 2 * ε ^ 2) - K := by field_simp
  rw [this]
  linarith

/-- **How well the clocks agree after the comparison.** The mean square of the disagreement, over all outcomes with their chances, is at most `(2 + ε) ^ 2 / L`. -/
theorem Pair.average (hL : L ≠ 0) (one : ‖Φ‖ = 1) {ε : ℝ} (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) : ∑ k : Fin L, ‖b (left a b L (mark L ^ (k : ℕ)) Φ) - mark L ^ (k : ℕ) • a (left a b L (mark L ^ (k : ℕ)) Φ)‖ ^ 2 ≤ (2 + ε) ^ 2 / L := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set p : Fin L → ℝ := fun k => ‖b (left a b L (mark L ^ (k : ℕ)) Φ) - a (adjoint a (b (left a b L (mark L ^ (k : ℕ)) Φ)))‖ with hp
  have p0 : ∀ k, 0 ≤ p k := fun k => norm_nonneg _
  have sq : ∑ k, p k ^ 2 ≤ ε ^ 2 / L := by
    have e := left_len (a := a) (b := b) hL (b - a * adjoint a * b) Φ
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at e
    rw [hp]
    simp only
    rw [e, inv_mul_eq_div]
    gcongr
    have t : ∀ l ∈ Finset.range L, ‖b ((ahead a b ^ l) Φ) - a (adjoint a (b ((ahead a b ^ l) Φ)))‖ ^ 2 ≤ ‖(ahead a b ^ l) Φ‖ ^ 2 - ‖(ahead a b ^ (l + 1)) Φ‖ ^ 2 := fun l _ => by
      refine (h.lost _).trans ?_
      have g := pow_le_pow_left₀ (norm_nonneg _) (h.b_le ((ahead a b ^ l) Φ)) 2
      rw [pow_succ' (ahead a b), ContinuousLinearMap.mul_apply (ahead a b)]
      show _ - ‖adjoint a (b _)‖ ^ 2 ≤ _ - ‖adjoint a (b _)‖ ^ 2
      linarith
    refine (Finset.sum_le_sum t).trans ?_
    rw [Finset.sum_range_sub' (fun l => ‖(ahead a b ^ l) Φ‖ ^ 2)]
    have := h.high (by omega : L ≤ L + K) high
    simp only [pow_zero, ContinuousLinearMap.one_apply, one]
    linarith
  have sum : ∑ k, p k ≤ ε := by
    refine le_of_sq_le_sq ?_ e0
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin L => (1 : ℝ)) p
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at c
    refine c.trans ((mul_le_mul_of_nonneg_left sq L0.le).trans_eq ?_)
    field_simp
  refine (Finset.sum_le_sum fun k _ => (?_ : _ ≤ (2 / (L : ℝ)) ^ 2 + 4 / L * p k + p k ^ 2)).trans ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (h.agrees hL one (by rw [norm_pow, mark_norm, one_pow])) 2).trans_eq ?_
    simp only [hp]
    ring
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have a1 : (L : ℝ) * (2 / L) ^ 2 = 4 / L := by field_simp; norm_num
    have a2 : 4 / (L : ℝ) * ∑ k, p k ≤ 4 / L * ε := mul_le_mul_of_nonneg_left sum (by positivity)
    have a3 : (2 + ε) ^ 2 / (L : ℝ) = 4 / L + 4 / L * ε + ε ^ 2 / L := by field_simp; ring
    rw [a1, a3]
    linarith

end chances

/-- What an outcome `χ` with the answer `w` has to satisfy so that the clocks in it are good ones: it can happen, the two hands do nearly the same to it once the second one is set back by `w`, and both hands still show something. -/
structure Good (a b : V →L[ℂ] V) (w : ℂ) (K : ℕ) (δ ε : ℝ) (χ : V) : Prop where
  some : χ ≠ 0
  close : ‖b χ - w • a χ‖ ≤ δ * ‖χ‖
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
theorem Two.lasting {c : V →L[ℂ] V} (h' : Two U a c ω) (full : a * adjoint a = 1) (whole : adjoint a * a = 1) (bc : b * c = c * b) (hL : L ≠ 0) (w : ℂ) (v : V) :
    ∑ k : Fin L, ‖b (left a c L (mark L ^ (k : ℕ)) v) - w • a (left a c L (mark L ^ (k : ℕ)) v)‖ ^ 2 ≤ ‖b v - w • a v‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have com : Commute (b - w • a) (ahead a c) := by
    refine Commute.sub_left ?_ (Commute.smul_left ?_ w)
    · show b * (adjoint a * c) = adjoint a * c * b
      rw [← mul_assoc, ← h.free, mul_assoc, bc, mul_assoc]
    · show a * (adjoint a * c) = adjoint a * c * a
      rw [← mul_assoc, full, one_mul, mul_assoc, ← h'.apart, ← mul_assoc, whole, one_mul]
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
theorem Two.crowd (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hw : ‖w‖ = 1) (e0 : 0 ≤ ε) (good : Good a b w K δ ε (left a b L w Φ)) : Crowd U (both a b w) (found a b L w Φ) K ω δ ε := by
  have ww : conj w * w = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have cw : ‖conj w‖ = 1 := by rw [RCLike.norm_conj, hw]
  set χ := left a b L w Φ with hχ
  have x0 : 0 < ‖χ‖ := norm_pos_iff.mpr good.some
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
    exact good.close
  refine ⟨⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, e0⟩, fun t => ?_, fun t i v => ?_, h.runs⟩
  · have := n 1
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inv_mul_cancel₀ x0.ne'] at this
    exact this
  · cases i
    · exact h.short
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

end emerge

section most
variable {K : ℕ} {δ ε ε' : ℝ} (h : Pair a b)
include h

open Classical in
/-- **Nearly every comparison leaves good clocks.** The chance of all outcomes in which the clocks agree up to `δ` and still show something is nearly one, if the comparison has many marks `L`. The state may be any state in which the difference can be asked `L + K` times and something is found, except with the chance `ε ^ 2`. If the first hand can be set back from every position, this says that the second clock is not in one of its `L + K` lowest steps (`Pair.ahead_pow`). For perfect clocks `ε = 0`. -/
theorem Pair.often (one : ‖Φ‖ = 1) (hL : L ≠ 0) (d0 : 0 < δ) (e : 0 ≤ ε) (e0 : 0 < ε') (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) :
    1 - ε ^ 2 - (2 + ε) ^ 2 / (L * δ ^ 2) - (3 * ε ^ 2 + K / L) / ε' ^ 2 ≤ ∑ k : Fin L, if Good a b (mark L ^ (k : ℕ)) K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) then ‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 else 0 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have x1 := h.sum_le hL one
  have x0 := h.second_clear hL high (Nat.zero_le K)
  have xb := h.second_clear hL high (Nat.sub_le K 1)
  have xa := h.first_clear one hL high (Nat.sub_le K 1)
  have xd := h.average hL one e high
  simp only [pow_zero, ContinuousLinearMap.one_apply] at x0
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  set q : Fin L → ℝ := fun k => ‖b (χ k) - mark L ^ (k : ℕ) • a (χ k)‖ with hq
  have ale : ∀ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2 ≤ ‖χ k‖ ^ 2 := fun k => by
    gcongr
    exact Foretold.pow_small h.a_le _ _
  have ble : ∀ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2 ≤ ‖χ k‖ ^ 2 := fun k => by
    gcongr
    exact Foretold.pow_small h.b_le _ _
  have each : ∀ k, ‖χ k‖ ^ 2 - q k ^ 2 / δ ^ 2 - (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ if Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k) then ‖χ k‖ ^ 2 else 0 := fun k => by
    have p1 : 0 ≤ q k ^ 2 / δ ^ 2 := by positivity
    have p2 : 0 ≤ (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr (ale k)) (by positivity)
    have p3 : 0 ≤ (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr (ble k)) (by positivity)
    split_ifs with g
    · linarith
    · by_cases c0 : χ k = 0
      · have : ‖χ k‖ ^ 2 = 0 := by rw [c0, norm_zero]; norm_num
        linarith
      by_cases c1 : q k ≤ δ * ‖χ k‖
      · by_cases c2 : (1 - ε' ^ 2) * ‖χ k‖ ^ 2 ≤ ‖(a ^ (K - 1)) (χ k)‖ ^ 2
        · have c3 : ¬ (1 - ε' ^ 2) * ‖χ k‖ ^ 2 ≤ ‖(b ^ (K - 1)) (χ k)‖ ^ 2 := fun c3 => g ⟨c0, c1, c2, c3⟩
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
      · have : ‖χ k‖ ^ 2 ≤ q k ^ 2 / δ ^ 2 := by
          push_neg at c1
          have s : (δ * ‖χ k‖) ^ 2 ≤ q k ^ 2 := by gcongr
          rw [le_div_iff₀ (by positivity)]
          rw [mul_pow] at s
          linarith
        linarith
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => each k)
  have split : ∑ k : Fin L, (‖χ k‖ ^ 2 - q k ^ 2 / δ ^ 2 - (‖χ k‖ ^ 2 - ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (‖χ k‖ ^ 2 - ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2) = ∑ k, ‖χ k‖ ^ 2 - (∑ k, q k ^ 2) / δ ^ 2 - (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 - (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [split]
  have e4 : (∑ k, q k ^ 2) / δ ^ 2 ≤ (2 + ε) ^ 2 / (L * δ ^ 2) := by
    rw [← div_div]
    gcongr
  have ea : (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(a ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ (2 * ε ^ 2 + K / L) / ε' ^ 2 := by
    gcongr
    linarith
  have eb : (∑ k, ‖χ k‖ ^ 2 - ∑ k, ‖(b ^ (K - 1)) (χ k)‖ ^ 2) / ε' ^ 2 ≤ ε ^ 2 / ε' ^ 2 := by
    gcongr
    linarith
  have es : (3 * ε ^ 2 + K / L) / ε' ^ 2 = (2 * ε ^ 2 + K / L) / ε' ^ 2 + ε ^ 2 / ε' ^ 2 := by ring
  rw [es]
  linarith

/-- **Nobody else can tell that the clocks have been compared.** Whatever leaves the difference of the two clocks alone sees the same before and after, up to `ε`. -/
theorem Pair.unseen (one : ‖Φ‖ = 1) (hL : L ≠ 0) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (apart : B * ahead a b = ahead a b * B) :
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
  · exact h.high (by have := Finset.mem_range.mp hl; omega : l ≤ L + K) high
  · gcongr
    simpa [one] using B.le_opNorm Φ

end most

section time
variable {K : ℕ} {δ ε ε' : ℝ} (h : Two U a b ω)
include h

open Classical in
/-- **Every state that never changes and has two clocks in it is a mixture of histories.** The two clocks run by one law and do not disturb each other. That they agree is not assumed. Compare them with `L` marks. For every outcome that is `Good`, and nearly all are (`Pair.often`), what is left is a history `told` with the law, in which both clocks show the time (`Two.crowd`, `Unfolds.Crowd.history`). Everything that leaves the second clock and the difference of the two clocks alone sees the first state `Φ` as the mixture of these histories: it shows in `Φ` the average over the outcomes and over all times. The error goes to zero if the marks `L` are many, the wanted errors `δ` and `ε'` are small, and the difference can always be asked `L + K` times (`ε = 0`). -/
theorem Two.time {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hL : L ≠ 0) (d0 : 0 < δ) (e0 : 0 ≤ ε) (e1 : 0 < ε') (fits : (K - 1) * δ + ε' ≤ 1 / 2) (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (alone : B * b = b * B) (apart : B * ahead a b = ahead a b * B) :
    ‖(∑ k : Fin L, if Good a b (mark L ^ (k : ℕ)) K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) then ((‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0) - ⟪Φ, B Φ⟫_ℂ‖ ≤ (ε + ε ^ 2 + (2 + ε) ^ 2 / (L * δ ^ 2) + (3 * ε ^ 2 + K / L) / ε' ^ 2 + 4 * ((K - 1) * δ + ε')) * ‖B‖ := by
  have often := h.often (K := K) one hL d0 e0 e1 high
  have unseen := h.unseen one hL e0 high apart
  have all := h.sum_le hL one
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  set f := 4 * (((K : ℝ) - 1) * δ + ε') with hf
  have f0 : 0 ≤ f := by
    have : 0 ≤ ((K : ℝ) - 1) * δ := mul_nonneg (by linarith) d0.le
    rw [hf]; linarith
  set P : Fin L → Prop := fun k => Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k) with hP
  set G : Fin L → ℂ := fun k => if P k then ((‖χ k‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0 with hG
  have each : ∀ k, ‖G k - ⟪χ k, B (χ k)⟫_ℂ‖ ≤ (f * ‖χ k‖ ^ 2 + (‖χ k‖ ^ 2 - if P k then ‖χ k‖ ^ 2 else 0)) * ‖B‖ := fun k => by
    by_cases g : P k
    · have w1 : ‖mark L ^ (k : ℕ)‖ = 1 := by rw [norm_pow, mark_norm, one_pow]
      have hist := ((h.crowd rest w1 e1.le g).history round hK fits).2.2 true B (by
        simp only [both, if_true]
        rw [mul_smul_comm, alone, smul_mul_assoc])
      have x0 : ‖χ k‖ ≠ 0 := norm_ne_zero_iff.mpr g.some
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

/-- **`Φ` is a mixture of histories with `K` moments, up to `x`.** Two clocks with the hands `a` and `b` have been compared with `L` marks. There is one history `ψ k` for each answer `w k`, with a weight `p k`. The weights add up to one, up to `3 x`. In each history that has a weight:

* The state at a later time is what the law `U` makes of the state at the earlier time.
* Both clocks show the time, up to `5 / √K`, once the second one is set back by the answer.

For everything that leaves the second clock and the difference of the two clocks alone, `Φ` shows the average over these histories and over all times, up to `11 x`. -/
def Mixture (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (T : ℝ) [Fact (0 < T)] (ω : ℝ) (Φ : V) (K L : ℕ) (x : ℝ) : Prop :=
  ∃ (p : Fin L → ℝ) (w : Fin L → ℂ) (ψ : Fin L → ℝ → V), (∀ k, 0 ≤ p k ∧ ‖w k‖ = 1) ∧ 1 - 3 * x ≤ ∑ k, p k ∧ ∑ k, p k ≤ 1 ∧
    (∀ k, p k ≠ 0 → (∀ s t, ∃ q : ℂ, ‖q‖ = 1 ∧ ψ k (t + s) = q • U s (ψ k t)) ∧ Clock (fun _ => a) (ψ k) T ω (5 / √K) ∧ Clock (fun _ => conj (w k) • b) (ψ k) T ω (5 / √K)) ∧
    ∀ B : V →L[ℂ] V, B * b = b * B → B * ahead a b = ahead a b * B → ‖∑ k, (p k : ℂ) * given T (ψ k) 1 (fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 11 * x * ‖B‖

/-- **The whole result in one statement.** Take a state `Φ` that never changes and two clocks that the law turns at one rate. Let `K` be a number of moments and `x` an error of at most `1 / 4`. Compare the clocks with `L ≥ 5 K ^ 2 / x ^ 3` marks. Let the chance that nothing is found if the difference is asked `L + K` times be at most `x ^ 4`. Then `Φ` is a mixture of histories with `K` moments, up to `x`, in the sense of `Mixture`. -/
theorem Two.histories {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ L) (high : 1 - x ^ 4 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) : Mixture U a b T ω Φ K L x := by
  classical
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have L0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) many
  have hL : L ≠ 0 := by rintro rfl; exact absurd L0 (by simp)
  have hd : 0 < x / K := by positivity
  have e2 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have high' : 1 - (x ^ 2) ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2 := by rw [e2]; exact high
  have g1 : ((K : ℝ) - 1) * (x / K) ≤ x := by
    rw [mul_div_assoc', div_le_iff₀ K0]
    nlinarith
  have fits : ((K : ℝ) - 1) * (x / K) + x ≤ 1 / 2 := by linarith
  have x2 : x ^ 2 ≤ x / 4 := by nlinarith
  have x4 : x ^ 4 ≤ x / 64 := by nlinarith [mul_nonneg x0.le x0.le, sq_nonneg (x ^ 2)]
  have many' : 5 * (K : ℝ) ^ 2 ≤ L * x ^ 3 := by rwa [div_le_iff₀ (by positivity)] at many
  have g2 : (2 + x ^ 2) ^ 2 / (L * (x / K) ^ 2) ≤ x := by
    rw [div_le_iff₀ (by positivity)]
    have : (x : ℝ) * (L * (x / K) ^ 2) = L * x ^ 3 / K ^ 2 := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have : (2 + x ^ 2) ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg (K : ℝ)]
  have g3 : (3 * (x ^ 2) ^ 2 + K / L) / x ^ 2 ≤ x := by
    rw [div_le_iff₀ (by positivity)]
    have : (K : ℝ) / L ≤ x ^ 3 / 5 := by
      rw [div_le_div_iff₀ L0 (by norm_num)]
      nlinarith
    nlinarith [pow_pos x0 3]
  have often := h.often (K := K) (δ := x / K) one hL hd (sq_nonneg x) x0 high'
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  have w1 : ∀ k : Fin L, ‖mark L ^ (k : ℕ)‖ = 1 := fun k => by rw [norm_pow, mark_norm, one_pow]
  refine ⟨fun k => if Good a b (mark L ^ (k : ℕ)) K (x / K) x (χ k) then ‖χ k‖ ^ 2 else 0, fun k => mark L ^ (k : ℕ), fun k => told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω, fun k => ⟨?_, w1 k⟩, ?_, ?_, fun k pk => ?_, fun B alone apart => ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · refine le_trans ?_ often
    linarith
  · refine (Finset.sum_le_sum fun k _ => ?_).trans (h.sum_le hL one)
    split_ifs
    · exact le_rfl
    · positivity
  · have g : Good a b (mark L ^ (k : ℕ)) K (x / K) x (χ k) := by
      by_contra n
      exact pk (if_neg n)
    obtain ⟨law, clock, -⟩ := (h.crowd rest (w1 k) x0.le g).history (T := T) round hK fits
    have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr K0
    have small : 2 * (√(K : ℝ) * (x / K) + 2 / √K) ≤ 5 / √K := by
      have : √(K : ℝ) * (x / K) = x / √K := by
        rw [mul_div_assoc', div_eq_div_iff K0.ne' s0.ne', mul_right_comm, Real.mul_self_sqrt K0.le]
        ring
      rw [this, ← add_div, mul_div_assoc']
      gcongr
      linarith
    have c : ∀ i, Clock (fun _ => both a b (mark L ^ (k : ℕ)) i) (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) T ω (5 / √K) := fun i =>
      ⟨(clock i).one, (clock i).small, fun t t0 t1 => ((clock i).shows t t0 t1).trans small, (clock i).runs, (clock i).round⟩
    exact ⟨law, c false, by simpa [both] using c true⟩
  · have m := h.time (T := T) one rest round hK hL hd (sq_nonneg x) x0 fits high' alone apart
    have e : ∀ k : Fin L, (((if Good a b (mark L ^ (k : ℕ)) K (x / K) x (χ k) then ‖χ k‖ ^ 2 else 0 : ℝ) : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) = if Good a b (mark L ^ (k : ℕ)) K (x / K) x (χ k) then ((‖χ k‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0 := fun k => by
      split_ifs
      · rfl
      · rw [Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_congr rfl fun k _ => e k]
    refine m.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith

end time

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
  have size : ∀ i, ‖Nochoice.spun (angle i) (1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 := fun i => (Nochoice.spun_small (angle_norm _) _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
  refine ⟨⟨size _, size _, swap (angle_norm _) (angle_norm _), ?_⟩, ticks false, ticks true, one_ne_zero⟩
  rw [Nochoice.spun_star (angle_norm _), st]
  exact swap (cn _) (angle_norm _)

/-- The hands of these clocks can be set back from every position. -/
theorem two_full : Nochoice.spun (angle false) (1 : ℂ →L[ℂ] ℂ) * adjoint (Nochoice.spun (angle false) (1 : ℂ →L[ℂ] ℂ)) = 1 := by
  have cn : ∀ (i : Bool) (g : ℝ × ℝ), ‖conj (angle i g)‖ = 1 := fun i g => by rw [RCLike.norm_conj, angle_norm]
  have st : adjoint (1 : ℂ →L[ℂ] ℂ) = 1 := star_one _
  have held : ∀ {q : ℝ × ℝ → ℂ}, (∀ g, ‖q g‖ = 1) → ∀ {f : ℝ × ℝ → ℂ}, Held f → Held fun g => q g • (1 : ℂ →L[ℂ] ℂ) (f g) := fun hq f hf => by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun g => by rw [norm_smul, hq, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
  rw [Nochoice.spun_star (angle_norm _), st]
  refine agree fun f hf => ?_
  rw [ContinuousLinearMap.mul_apply, Nochoice.spun_as (cn _) _ hf, Nochoice.spun_as (angle_norm _) _ (held (cn _) hf)]
  refine congrArg as (funext fun g => ?_)
  simp only [ContinuousLinearMap.one_apply]
  rw [smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, angle_norm]
  simp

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
#print axioms Pair.back
#print axioms Pair.a_le
#print axioms Pair.b_le
#print axioms Pair.ahead_le
#print axioms Pair.ahead_small
#print axioms ahead_norm
#print axioms Pair.lost
#print axioms Pair.split
#print axioms Pair.com
#print axioms Two.back_ticks
#print axioms Two.steady
#print axioms Two.steady_pow
#print axioms Two.rest
#print axioms Pair.agrees
#print axioms left_sum
#print axioms left_sq
#print axioms left_len
#print axioms Pair.ahead_pow
#print axioms Pair.high
#print axioms Pair.back_pow
#print axioms Pair.second_high
#print axioms Pair.first_high
#print axioms Pair.sum_le
#print axioms Pair.second_clear
#print axioms Pair.first_clear
#print axioms Pair.average
#print axioms Two.stays
#print axioms Two.lasting
#print axioms Two.crowd
#print axioms Pair.often
#print axioms Pair.unseen
#print axioms Two.time
#print axioms Two.histories
#print axioms two
#print axioms two_full
#print axioms strange_rest
end Matched
