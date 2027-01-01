import Matched
import Loosely
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/- **Clocks that gain and lose can be compared as well.** In `Matched` the law turns both hands exactly evenly, and it does nothing at all to the state of the whole. Real clocks are disturbed: by each other, by light, by everything. This page allows an error `γ` for the hands and an error `ρ` for the state. The comparison still works. It makes the error larger, and the page computes by how much. -/
namespace Meddled
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Two clocks that gain and lose.** During the stretch `T` the law turns both hands at the rate `ω`, up to `γ`. The error is measured as a length, for a state of the length one. It is one bound for the whole stretch, not an error for each second. The state of the whole has its own error `ρ`, which is asked for where it is used. -/
structure Shaken (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (T ω γ : ℝ) : Prop extends Pair a b where
  first : ∀ s, 0 ≤ s → s < T → ∀ v, ‖a (U s v) - turn (ω * s) • U s (a v)‖ ≤ γ * ‖v‖
  second : ∀ s, 0 ≤ s → s < T → ∀ v, ‖b (U s v) - turn (ω * s) • U s (b v)‖ ≤ γ * ‖v‖
  runs : ω ≠ 0

/-- What the errors cost: `8 √K (ρ + (L + K / 2) γ)`. Here `ρ` is how far the law changes the state, and `γ` is how unevenly it turns the hands. In an outcome of the length `n` this has to be divided by `n`. -/
noncomputable def cost (K L : ℕ) (ρ γ : ℝ) : ℝ := 8 * √K * (ρ + (L + K / 2) * γ)

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {a b : V →L[ℂ] V} {T ω ρ γ : ℝ} {Φ : V} {L : ℕ} {w : ℂ}

section sums

/-- What is left, written as a sum. -/
theorem left_eq (hL : L ≠ 0) (w : ℂ) (v : V) : left a b L w v = (L : ℂ)⁻¹ • ∑ l ∈ Finset.range L, conj w ^ l • (ahead a b ^ l) v := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [left, ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt L0.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  rfl

/-- The sum of `L` lengths, if their squares add up to at most `r ^ 2`. -/
theorem lengths {x : Fin L → ℝ} {r : ℝ} (r0 : 0 ≤ r) (h : ∑ k, x k ^ 2 ≤ r ^ 2) : ∑ k, x k ≤ √L * r := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), mul_comm]
  exact c.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L))

end sums

section pair
variable {K : ℕ} {δ ε ε' : ℝ} (h : Pair a b)
include h

/-- No outcome has more than the whole chance. -/
theorem left_le (hL : L ≠ 0) (hw : ‖w‖ = 1) (v : V) : ‖left a b L w v‖ ≤ ‖v‖ := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [left_eq hL, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ L0]
  refine (norm_sum_le_of_le _ fun l _ => (?_ : _ ≤ ‖v‖)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [norm_smul, norm_pow, RCLike.norm_conj, hw, one_pow, one_mul]
  exact Foretold.pow_small h.ahead_le l v

open Classical in
/-- **Good outcomes that are also not too rare.** Those shorter than `c` cost at most the chance `√L c`. -/
theorem common (one : ‖Φ‖ = 1) (hL : L ≠ 0) (d0 : 0 < δ) (e0 : 0 ≤ ε) (e1 : 0 < ε') (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {c : ℝ} (c0 : 0 ≤ c) :
    1 - ε ^ 2 - (2 + ε) ^ 2 / (L * δ ^ 2) - (3 * ε ^ 2 + K / L) / ε' ^ 2 - √L * c ≤ ∑ k : Fin L, if Good a b (mark L ^ (k : ℕ)) K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) ∧ c ≤ ‖left a b L (mark L ^ (k : ℕ)) Φ‖ then ‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 else 0 := by
  have o := h.often (K := K) one hL d0 e0 e1 high
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  have len : ∑ k, ‖χ k‖ ≤ √L := (lengths zero_le_one ((h.sum_le hL one).trans_eq (one_pow 2).symm)).trans_eq (mul_one _)
  have each : ∀ k : Fin L, (if Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k) then ‖χ k‖ ^ 2 else 0) - c * ‖χ k‖ ≤ if Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k) ∧ c ≤ ‖χ k‖ then ‖χ k‖ ^ 2 else 0 := fun k => by
    have r := mul_nonneg c0 (norm_nonneg (χ k))
    by_cases g : Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k)
    · by_cases g2 : c ≤ ‖χ k‖
      · rw [if_pos g, if_pos ⟨g, g2⟩]
        linarith
      · rw [if_pos g, if_neg fun q => g2 q.2, sq]
        linarith [mul_le_mul_of_nonneg_right (not_le.mp g2).le (norm_nonneg (χ k))]
    · rw [if_neg g, if_neg fun q => g q.1]
      linarith
  have s := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => each k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at s
  linarith [mul_le_mul_of_nonneg_left len c0]

end pair

/-- Clocks that run evenly are a special case, with the error `0`. -/
theorem even (h : Two U a b ω) (T : ℝ) : Shaken U a b T ω 0 where
  toPair := h.toPair
  first s _ _ v := by rw [h.first, sub_self, norm_zero, zero_mul]
  second s _ _ v := by rw [h.second, sub_self, norm_zero, zero_mul]
  runs := h.runs

section law
variable (h : Shaken U a b T ω γ)
include h

/-- The law turns the first hand back as evenly as it turns it on, with the same error. -/
theorem Shaken.back_ticks {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (v : V) : ‖adjoint a (U s v) - conj (turn (ω * s)) • U s (adjoint a v)‖ ≤ γ * ‖v‖ := by
  set e := adjoint a (U s v) - conj (turn (ω * s)) • U s (adjoint a v) with he
  set x := (U s).symm e with hx
  have xe : U s x = e := LinearIsometryEquiv.apply_symm_apply _ _
  have xn : ‖x‖ = ‖e‖ := LinearIsometryEquiv.norm_map _ _
  have k := h.first s s0 sT x
  have q : ⟪e, e⟫_ℂ = ⟪a (U s x) - turn (ω * s) • U s (a x), U s v⟫_ℂ := by
    have q1 : ⟪e, adjoint a (U s v)⟫_ℂ = ⟪a (U s x), U s v⟫_ℂ := by rw [adjoint_inner_right, xe]
    have q2 : ⟪e, U s (adjoint a v)⟫_ℂ = ⟪U s (a x), U s v⟫_ℂ := by rw [← xe, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, adjoint_inner_right]
    calc ⟪e, e⟫_ℂ = ⟪e, adjoint a (U s v) - conj (turn (ω * s)) • U s (adjoint a v)⟫_ℂ := by rw [← he]
      _ = _ := by rw [inner_sub_right, inner_smul_right, q1, q2, inner_sub_left, inner_smul_left]
  have n : ‖e‖ * ‖e‖ ≤ γ * ‖v‖ * ‖e‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (a (U s x) - turn (ω * s) • U s (a x)) (U s v)
    rw [← q, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map] at this
    have r : ‖((‖e‖ : ℝ) : ℂ) ^ 2‖ = ‖e‖ * ‖e‖ := by rw [norm_pow, Complex.norm_real, norm_norm, sq]
    calc ‖e‖ * ‖e‖ = _ := r.symm
      _ ≤ _ := this
      _ ≤ γ * ‖x‖ * ‖v‖ := mul_le_mul_of_nonneg_right k (norm_nonneg _)
      _ = γ * ‖v‖ * ‖e‖ := by rw [xn]; ring
  rcases (norm_nonneg e).eq_or_lt with z | z
  · rw [← z]
    exact (norm_nonneg _).trans (h.first s s0 sT v)
  · exact le_of_mul_le_mul_right n z

/-- **How far one clock is ahead of the other hardly changes by the law**: by at most `2 γ`. One clock may gain while the other loses, so the number `2` is the best one for small `γ`. That it is the best is not proved here. -/
theorem Shaken.steady {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (v : V) : ‖ahead a b (U s v) - U s (ahead a b v)‖ ≤ 2 * γ * ‖v‖ := by
  have g0 : 0 ≤ γ * ‖v‖ := (norm_nonneg _).trans (h.first s s0 sT v)
  have uu : turn (ω * s) * conj (turn (ω * s)) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have e : ahead a b (U s v) - U s (ahead a b v) = adjoint a (b (U s v) - turn (ω * s) • U s (b v)) + turn (ω * s) • (adjoint a (U s (b v)) - conj (turn (ω * s)) • U s (adjoint a (b v))) := by
    simp only [ahead, ContinuousLinearMap.mul_apply]
    rw [map_sub, map_smul, smul_sub, smul_smul, uu, one_smul]
    abel
  have p1 := (h.toPair.back (b (U s v) - turn (ω * s) • U s (b v))).trans (h.second s s0 sT v)
  have p2 : ‖adjoint a (U s (b v)) - conj (turn (ω * s)) • U s (adjoint a (b v))‖ ≤ γ * ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with z | z
    · have : v = 0 := norm_eq_zero.mp z.symm
      simp [this]
    · refine (h.back_ticks s0 sT (b v)).trans (mul_le_mul_of_nonneg_left (h.toPair.b_le v) ?_)
      exact nonneg_of_mul_nonneg_left g0 z
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, turn_norm, one_mul]
  linarith

/-- The same after `l` steps: the errors add up to `2 l γ`. -/
theorem Shaken.steady_pow {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (l : ℕ) (v : V) : ‖(ahead a b ^ l) (U s v) - U s ((ahead a b ^ l) v)‖ ≤ 2 * l * γ * ‖v‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have g0 : 0 ≤ γ * ‖v‖ := (norm_nonneg _).trans (h.first s s0 sT v)
    have e : (ahead a b ^ (l + 1)) (U s v) - U s ((ahead a b ^ (l + 1)) v) = ahead a b ((ahead a b ^ l) (U s v) - U s ((ahead a b ^ l) v)) + (ahead a b (U s ((ahead a b ^ l) v)) - U s (ahead a b ((ahead a b ^ l) v))) := by
      rw [map_sub, pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      abel
    have p1 := (h.toPair.ahead_le ((ahead a b ^ l) (U s v) - U s ((ahead a b ^ l) v))).trans ih
    have p2 : ‖ahead a b (U s ((ahead a b ^ l) v)) - U s (ahead a b ((ahead a b ^ l) v))‖ ≤ 2 * γ * ‖v‖ := by
      rcases (norm_nonneg v).eq_or_lt with z | z
      · have : v = 0 := norm_eq_zero.mp z.symm
        simp [this]
      · refine (h.steady s0 sT _).trans (mul_le_mul_of_nonneg_left (Foretold.pow_small h.toPair.ahead_le l v) ?_)
        have := nonneg_of_mul_nonneg_left g0 z
        linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

/-- What the law does to the state after `l` steps of the difference, if it does nothing to the state itself but turn its phase by `p`, up to `ρ`. -/
theorem Shaken.step {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (one : ‖Φ‖ = 1) {p : ℂ} (hp : ‖U s Φ - p • Φ‖ ≤ ρ) (l : ℕ) : ‖U s ((ahead a b ^ l) Φ) - p • (ahead a b ^ l) Φ‖ ≤ ρ + 2 * l * γ := by
  have e : U s ((ahead a b ^ l) Φ) - p • (ahead a b ^ l) Φ = (ahead a b ^ l) (U s Φ - p • Φ) - ((ahead a b ^ l) (U s Φ) - U s ((ahead a b ^ l) Φ)) := by
    rw [map_sub, map_smul]
    abel
  have p1 := (Foretold.pow_small h.toPair.ahead_le l (U s Φ - p • Φ)).trans hp
  have p2 := h.steady_pow s0 sT l Φ
  rw [one, mul_one] at p2
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **After the comparison the state still hardly changes.** The error grows with the number of marks: from `ρ` to `ρ + (L - 1) γ`. What is left is not yet brought back to the length one here. -/
theorem Shaken.rest {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (one : ‖Φ‖ = 1) {p : ℂ} (hp : ‖U s Φ - p • Φ‖ ≤ ρ) (hL : L ≠ 0) (hw : ‖w‖ = 1) : ‖U s (left a b L w Φ) - p • left a b L w Φ‖ ≤ ρ + (L - 1) * γ := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have e : U s (left a b L w Φ) - p • left a b L w Φ = (L : ℂ)⁻¹ • ∑ l ∈ Finset.range L, conj w ^ l • (U s ((ahead a b ^ l) Φ) - p • (ahead a b ^ l) Φ) := by
    simp only [left_eq hL, map_smul, map_sum]
    rw [smul_comm p, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_sub, smul_comm p]
  have odd : ∀ n : ℕ, ∑ l ∈ Finset.range n, (ρ + 2 * (l : ℝ) * γ) = n * (ρ + (n - 1) * γ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ L0]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun l : ℕ => ρ + 2 * (l : ℝ) * γ) fun l _ => ?_).trans_eq (odd L))
  rw [norm_smul, norm_pow, RCLike.norm_conj, hw, one_pow, one_mul]
  exact h.step s0 sT one hp l

/-- **On average over the outcomes** the error is not much more than `ρ + L γ` even after what is left has been brought back to the length one. The sum here is the mean square of that error, each outcome taken with its chance. Rare outcomes may have a larger error. This holds for each time `s` alone. -/
theorem Shaken.rest_average {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) (one : ‖Φ‖ = 1) {p : ℂ} (hp : ‖U s Φ - p • Φ‖ ≤ ρ) (hL : L ≠ 0) : ∑ k : Fin L, ‖U s (left a b L (mark L ^ (k : ℕ)) Φ) - p • left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 ≤ 4 / 3 * (ρ + L * γ) ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set C : V →L[ℂ] V := ((U s : V ≃L[ℂ] V) : V →L[ℂ] V) - p • 1 with hC
  have Ca : ∀ v, C v = U s v - p • v := fun v => rfl
  have e2 := left_len (a := a) (b := b) hL C Φ
  simp only [Ca] at e2
  have g0 : 0 ≤ γ := by
    have := (norm_nonneg _).trans (h.first s s0 sT Φ)
    rwa [one, mul_one] at this
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hp
  have sq : ∀ n : ℕ, ∑ l ∈ Finset.range n, (ρ + 2 * (l : ℝ) * γ) ^ 2 ≤ n * ρ ^ 2 + 2 * n ^ 2 * (ρ * γ) + 4 / 3 * n ^ 3 * γ ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have q1 : 0 ≤ ρ * γ := mul_nonneg ρ0 g0
      have q2 : 0 ≤ (4 * (n : ℝ) + 4 / 3) * γ ^ 2 := by positivity
      linarith [show ((n : ℝ) + 1) * ρ ^ 2 + 2 * (n + 1) ^ 2 * (ρ * γ) + 4 / 3 * (n + 1) ^ 3 * γ ^ 2 - (n * ρ ^ 2 + 2 * n ^ 2 * (ρ * γ) + 4 / 3 * n ^ 3 * γ ^ 2) - (ρ + 2 * n * γ) ^ 2 = 2 * (ρ * γ) + (4 * n + 4 / 3) * γ ^ 2 by ring]
  rw [e2, inv_mul_le_iff₀ L0]
  calc _ ≤ ∑ l ∈ Finset.range L, (ρ + 2 * (l : ℝ) * γ) ^ 2 := Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (h.step s0 sT one hp l) 2
    _ ≤ L * ρ ^ 2 + 2 * L ^ 2 * (ρ * γ) + 4 / 3 * L ^ 3 * γ ^ 2 := sq L
    _ ≤ L * (4 / 3 * (ρ + L * γ) ^ 2) := by
      have q1 : 0 ≤ (L : ℝ) * ρ ^ 2 := by positivity
      have q2 : 0 ≤ (L : ℝ) ^ 2 * (ρ * γ) := by positivity
      linarith [show (L : ℝ) * (4 / 3 * (ρ + L * γ) ^ 2) - (L * ρ ^ 2 + 2 * L ^ 2 * (ρ * γ) + 4 / 3 * L ^ 3 * γ ^ 2) = 1 / 3 * (L * ρ ^ 2) + 2 / 3 * (L ^ 2 * (ρ * γ)) by ring]

end law

section emerge
variable {K : ℕ} {δ ε ε' : ℝ} (h : Shaken U a b T ω γ)
include h

/-- **Two clocks that gain and lose are loose clocks that agree, after they have been compared.** How far the law changes the state is now `ρ + (L - 1) γ`, divided by the length of what is left. How unevenly it turns the hands is still `γ`. So everything in `Loosely` holds for them. -/
theorem Shaken.loose (one : ‖Φ‖ = 1) (rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ) (hL : L ≠ 0) (hw : ‖w‖ = 1) (e0 : 0 ≤ ε) (good : Good a b w K δ ε (left a b L w Φ)) : Loosely.Loose U (both a b w) (found a b L w Φ) K T ω ((ρ + (L - 1) * γ) / ‖left a b L w Φ‖) γ δ ε := by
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
  have ag : Agree (both a b w) (found a b L w Φ) K δ ε := by
    refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, e0⟩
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
  refine ⟨ag, fun s s0 sT => ?_, fun s s0 sT i l _ => ?_, h.runs⟩
  · obtain ⟨p, p1, hp⟩ := rest s s0 sT
    refine ⟨p, p1, ?_⟩
    have e : U s (found a b L w Φ) - p • found a b L w Φ = ((‖χ‖⁻¹ : ℝ) : ℂ) • (U s χ - p • χ) := by
      rw [found, map_smul, smul_sub, smul_comm p]
    rw [e, norm_smul, Complex.norm_real, norm_inv, norm_norm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h.rest s0 sT one hp hL hw) (inv_nonneg.mpr x0.le)
  · have g0 : 0 ≤ γ := by
      have := (norm_nonneg _).trans (h.first s s0 sT Φ)
      rwa [one, mul_one] at this
    set x := (mean (both a b w) ^ l) (found a b L w Φ) with hx
    have xn : ‖x‖ ≤ 1 := (ag.pow_le l _).trans_eq ag.one
    have t : ‖both a b w i (U s x) - turn (ω * s) • U s (both a b w i x)‖ ≤ γ * ‖x‖ := by
      cases i
      · simpa [both] using h.first s s0 sT x
      · simp only [both, if_true, ContinuousLinearMap.smul_apply]
        rw [map_smul, smul_comm (turn (ω * s)), ← smul_sub, norm_smul, cw, one_mul]
        exact h.second s s0 sT x
    exact t.trans (mul_le_of_le_one_right g0 xn)

/-- **A history comes out of every good comparison.** The outcome `χ` must not be too rare: its length `‖χ‖` is at least `cost K L ρ γ`. Then the states `told`, made from what is left with the two clocks alone, are a history:

* **It has the law**, up to `cost K L ρ γ / (2 ‖χ‖)` in length.
* **Both clocks show the time in it**, up to `2 (√K δ + 2 / √K)`.
* **What is left is the even mixture of this history** for everything that leaves one of the two clocks alone, up to `4 ((K - 1) δ + ε) + cost K L ρ γ / ‖χ‖`. -/
theorem Shaken.history [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hL : L ≠ 0) (hw : ‖w‖ = 1) (e0 : 0 ≤ ε) (fits : (K - 1) * δ + ε ≤ 1 / 4) (common : cost K L ρ γ ≤ ‖left a b L w Φ‖) (good : Good a b w K δ ε (left a b L w Φ)) :
    (∀ s t, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s (Loosely.told (both a b w) (found a b L w Φ) K ω t) - p • Loosely.told (both a b w) (found a b L w Φ) K ω (t + s)‖ ≤ cost K L ρ γ / (2 * ‖left a b L w Φ‖)) ∧
    (∀ i, Clock (fun _ => both a b w i) (Loosely.told (both a b w) (found a b L w Φ) K ω) T ω (2 * (√K * δ + 2 / √K))) ∧
    ∀ (j : Bool) (B : V →L[ℂ] V), B * both a b w j = both a b w j * B → ‖(given T (Loosely.told (both a b w) (found a b L w Φ) K ω) 1 fun _ => B) - ⟪found a b L w Φ, B (found a b L w Φ)⟫_ℂ‖ ≤ (4 * ((K - 1) * δ + ε) + cost K L ρ γ / ‖left a b L w Φ‖) * ‖B‖ := by
  have x0 : 0 < ‖left a b L w Φ‖ := norm_pos_iff.mpr good.some
  set n := ‖left a b L w Φ‖ with hn
  have g0 : 0 ≤ γ := by
    have := (norm_nonneg _).trans (h.first 0 le_rfl Fact.out Φ)
    rwa [one, mul_one] at this
  have n1 : n ≤ 1 := (left_le h.toPair hL hw Φ).trans_eq one
  have q : Loosely.drift K ((ρ + (L - 1) * γ) / n) γ ≤ cost K L ρ γ / n / 8 := by
    have k0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have t : (K : ℝ) * γ / 2 ≤ K * γ / 2 / n := by
      rw [le_div_iff₀ x0]
      exact mul_le_of_le_one_right (by positivity) n1
    have e : cost K L ρ γ / n / 8 = √K * ((ρ + (L - 1) * γ) / n + (γ / n + K * γ / 2 / n)) := by rw [cost]; ring
    rw [e, Loosely.drift]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have := div_nonneg g0 x0.le
    linarith
  have q1 : cost K L ρ γ / n ≤ 1 := (div_le_one x0).mpr common
  obtain ⟨h1, h2, h3⟩ := (h.loose one rest hL hw e0 good).history round hK (by rw [← hn]; linarith)
  rw [← hn] at h1 h3
  refine ⟨fun s t s0 sT => ?_, h2, fun j B hB => (h3 j B hB).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  · obtain ⟨p, p1, hp⟩ := h1 s t s0 sT
    refine ⟨p, p1, hp.trans ?_⟩
    rw [mul_comm (2 : ℝ), ← div_div]
    linarith

open Classical in
/-- **A state that hardly changes and has two clocks in it is a mixture of histories.** The two clocks run by one law, up to `γ`, and do not disturb each other. The law leaves the state unchanged, up to `ρ`. That the clocks agree is not assumed. Compare them with `L` marks. Take the outcomes that are `Good` and not shorter than `c`, where `c` is at least `cost K L ρ γ`. How likely they are says `common`. What is left in such an outcome is a history `told` with the law, up to an error, and both clocks show the time in it (`Shaken.history`). Everything that leaves the second clock and the difference of the two clocks alone sees the first state `Φ` as the mixture of these histories.

The total error has these parts:

* `ε + ε ^ 2`: the difference of the clocks cannot always be stepped `L + K` times.
* `(2 + ε) ^ 2 / (L δ ^ 2)` and `(3 ε ^ 2 + K / L) / ε' ^ 2`: some outcomes are not good.
* `4 ((K - 1) δ + ε')`: the clocks in a good outcome do not agree exactly.
* `√L c`: the clocks gain and lose, and the state changes a little. This part also covers the outcomes that are too short. For the smallest `c` it is `8 √(K L) (ρ + (L + K / 2) γ)`. A larger `c` leaves out more outcomes, and the law is better in the others.

If `ρ` and `γ` go to zero first, then `L` to infinity and then `δ` and `ε'` to zero, all of it goes to zero for `ε = 0` (`enough`).

**The best number of marks.** More marks make the clocks agree better, but the error `γ` then counts more. For `ε = 0` and `ρ` much smaller than `L γ` the parts with `L` are nearly `A / L + C L √L`, with `A = 4 / δ ^ 2 + K / ε' ^ 2` and `C = 8 √K γ`. The sum is smallest for `L ^ (5 / 2) = 2 A / (3 C)`. Example: `γ = ρ = 2.4e-14` and the best `δ` and `ε'`. For `K = 10` the best `L` is about `1.6e7` and the total error is `0.21`. For `K = 100` it is about `1.9e7` and the total error is `0.85`. For `K = 1000` the total error is above one, so with this `γ` it says nothing there. These numbers were computed separately and are not part of the proof. -/
theorem Shaken.time [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hL : L ≠ 0) (d0 : 0 < δ) (e0 : 0 ≤ ε) (e1 : 0 < ε') (fits : (K - 1) * δ + ε' ≤ 1 / 4) {c : ℝ} (least : cost K L ρ γ ≤ c) (high : 1 - ε ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (alone : B * b = b * B) (apart : B * ahead a b = ahead a b * B) :
    ‖(∑ k : Fin L, if Good a b (mark L ^ (k : ℕ)) K δ ε' (left a b L (mark L ^ (k : ℕ)) Φ) ∧ c ≤ ‖left a b L (mark L ^ (k : ℕ)) Φ‖ then ((‖left a b L (mark L ^ (k : ℕ)) Φ‖ ^ 2 : ℝ) : ℂ) * given T (Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0) - ⟪Φ, B Φ⟫_ℂ‖ ≤ (ε + ε ^ 2 + (2 + ε) ^ 2 / (L * δ ^ 2) + (3 * ε ^ 2 + K / L) / ε' ^ 2 + 4 * ((K - 1) * δ + ε') + √L * c) * ‖B‖ := by
  have g0 : 0 ≤ γ := by
    have := (norm_nonneg _).trans (h.first 0 le_rfl Fact.out Φ)
    rwa [one, mul_one] at this
  have often := h.toPair.often (K := K) one hL d0 e0 e1 high
  have unseen := h.toPair.unseen one hL e0 high apart
  have all := h.toPair.sum_le hL one
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  set f := 4 * (((K : ℝ) - 1) * δ + ε') with hf
  have ρ0 : 0 ≤ ρ := by
    obtain ⟨p, _, hp⟩ := rest 0 le_rfl Fact.out
    exact (norm_nonneg _).trans hp
  have c0 : 0 ≤ c := le_trans (by rw [cost]; positivity) least
  have f0 : 0 ≤ f := by
    have : 0 ≤ ((K : ℝ) - 1) * δ := mul_nonneg (by linarith) d0.le
    rw [hf]; linarith
  have len : ∑ k, ‖χ k‖ ≤ √L := (lengths zero_le_one (all.trans_eq (one_pow 2).symm)).trans_eq (mul_one _)
  set P : Fin L → Prop := fun k => Good a b (mark L ^ (k : ℕ)) K δ ε' (χ k) with hP
  set G : Fin L → ℂ := fun k => if P k ∧ c ≤ ‖χ k‖ then ((‖χ k‖ ^ 2 : ℝ) : ℂ) * given T (Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0 with hG
  have each : ∀ k, ‖G k - ⟪χ k, B (χ k)⟫_ℂ‖ ≤ (f * ‖χ k‖ ^ 2 + c * ‖χ k‖ + (‖χ k‖ ^ 2 - if P k then ‖χ k‖ ^ 2 else 0)) * ‖B‖ := fun k => by
    have i : ‖⟪χ k, B (χ k)⟫_ℂ‖ ≤ ‖χ k‖ ^ 2 * ‖B‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [B.le_opNorm (χ k), norm_nonneg (χ k)]
    have r1 := mul_nonneg f0 (sq_nonneg ‖χ k‖)
    have r2 := mul_nonneg c0 (norm_nonneg (χ k))
    by_cases g : P k ∧ c ≤ ‖χ k‖
    · have x0 : 0 < ‖χ k‖ := norm_pos_iff.mpr g.1.some
      have w1 : ‖mark L ^ (k : ℕ)‖ = 1 := by rw [norm_pow, mark_norm, one_pow]
      have hist := (h.history one rest round hK hL w1 e1.le fits (least.trans g.2) g.1).2.2 true B (by
        simp only [both, if_true]
        rw [mul_smul_comm, alone, smul_mul_assoc])
      have e : ⟪χ k, B (χ k)⟫_ℂ = ((‖χ k‖ ^ 2 : ℝ) : ℂ) * ⟪found a b L (mark L ^ (k : ℕ)) Φ, B (found a b L (mark L ^ (k : ℕ)) Φ)⟫_ℂ := by
        have y0 : ((‖χ k‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x0.ne'
        rw [found, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_pow]
        change _ = ((‖χ k‖ : ℝ) : ℂ) ^ 2 * (((‖χ k‖ : ℝ) : ℂ)⁻¹ * (((‖χ k‖ : ℝ) : ℂ)⁻¹ * ⟪χ k, B (χ k)⟫_ℂ))
        field_simp
      rw [hG]
      simp only [if_pos g, if_pos g.1]
      rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), sub_self, add_zero]
      refine (mul_le_mul_of_nonneg_left (hist.trans (mul_le_mul_of_nonneg_right (add_le_add_left (div_le_div_of_nonneg_right least x0.le) _) (norm_nonneg _))) (by positivity)).trans_eq ?_
      change ‖χ k‖ ^ 2 * ((f + c / ‖χ k‖) * ‖B‖) = _
      field_simp
    · rw [hG]
      simp only [if_neg g]
      rw [zero_sub, norm_neg]
      refine i.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      by_cases g1 : P k
      · have short : ‖χ k‖ < c := not_le.mp fun g2 => g ⟨g1, g2⟩
        rw [if_pos g1, sub_self, add_zero, sq]
        have := mul_le_mul_of_nonneg_right short.le (norm_nonneg (χ k))
        linarith
      · rw [if_neg g1, sub_zero]
        linarith
  have s : ∑ k, G k - ⟪Φ, B Φ⟫_ℂ = ∑ k, (G k - ⟪χ k, B (χ k)⟫_ℂ) + (∑ k, ⟪χ k, B (χ k)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ) := by rw [Finset.sum_sub_distrib]; ring
  rw [s]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun k _ => each k) unseen).trans ?_)
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have fx : f * ∑ k, ‖χ k‖ ^ 2 ≤ f := mul_le_of_le_one_right f0 all
  have cx : c * ∑ k, ‖χ k‖ ≤ √L * c := (mul_le_mul_of_nonneg_left len c0).trans_eq (mul_comm _ _)
  linarith

/-- **`Φ` is nearly a mixture of histories with `K` moments, up to `x`.** This is `Matched.Mixture` for clocks that gain and lose. There is one history `ψ k` for each answer `w k`, with a weight `p k`. The weights add up to one, up to `4 x`. In each history that has a weight:

* The state at a later time is what the law `U` makes of the state at the earlier time, up to `x` in length. This is said for steps shorter than `T`.
* Both clocks show the time, up to `5 / √K`, once the second one is set back by the answer.

For everything that leaves the second clock and the difference of the two clocks alone, `Φ` shows the average over these histories and over all times, up to `12 x`. -/
def Nearly (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (T : ℝ) [Fact (0 < T)] (ω : ℝ) (Φ : V) (K L : ℕ) (x : ℝ) : Prop :=
  ∃ (p : Fin L → ℝ) (w : Fin L → ℂ) (ψ : Fin L → ℝ → V), (∀ k, 0 ≤ p k ∧ ‖w k‖ = 1) ∧ 1 - 4 * x ≤ ∑ k, p k ∧ ∑ k, p k ≤ 1 ∧
    (∀ k, p k ≠ 0 → (∀ s t, 0 ≤ s → s < T → ∃ q : ℂ, ‖q‖ = 1 ∧ ‖U s (ψ k t) - q • ψ k (t + s)‖ ≤ x) ∧ Clock (fun _ => a) (ψ k) T ω (5 / √K) ∧ Clock (fun _ => conj (w k) • b) (ψ k) T ω (5 / √K)) ∧
    ∀ B : V →L[ℂ] V, B * b = b * B → B * ahead a b = ahead a b * B → ‖∑ k, (p k : ℂ) * given T (ψ k) 1 (fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 12 * x * ‖B‖

omit h in
/-- The numbers for `Shaken.histories`. -/
theorem sizes {K L : ℕ} (hK : K ≠ 0) {x ρ γ : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 8) (many : 5 * K ^ 2 / x ^ 3 ≤ L) (ρ0 : 0 ≤ ρ) (g0 : 0 ≤ γ) (even : 5 * (√K * √L) * (ρ + L * γ) ≤ x ^ 2) :
    (K - 1) * (x / K) ≤ x ∧ x ^ 2 ≤ x / 8 ∧ x ^ 4 ≤ x / 64 ∧ (2 + x ^ 2) ^ 2 / (L * (x / K) ^ 2) ≤ x ∧ (3 * (x ^ 2) ^ 2 + K / L) / x ^ 2 ≤ x ∧ cost K L ρ γ ≤ cost K L ρ γ / (2 * x) ∧ 0 ≤ cost K L ρ γ / (2 * x) ∧ √L * (cost K L ρ γ / (2 * x)) ≤ x := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have L0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) many
  have g1 : ((K : ℝ) - 1) * (x / K) ≤ x := by
    rw [mul_div_assoc', div_le_iff₀ K0]
    nlinarith
  have x2 : x ^ 2 ≤ x / 8 := by nlinarith
  have x4 : x ^ 4 ≤ x / 64 := by nlinarith [mul_nonneg x0.le x0.le, sq_nonneg (x ^ 2)]
  have x3 : x ^ 3 ≤ 1 := pow_le_one₀ x0.le (by linarith)
  have many' : 5 * (K : ℝ) ^ 2 ≤ L * x ^ 3 := by rwa [div_le_iff₀ (by positivity)] at many
  have KL : (K : ℝ) ≤ L / 5 := by
    have : (L : ℝ) * x ^ 3 ≤ L := mul_le_of_le_one_right L0.le x3
    nlinarith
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
  have cost0 : 0 ≤ cost K L ρ γ := by rw [cost]; positivity
  have least : cost K L ρ γ ≤ cost K L ρ γ / (2 * x) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right cost0 (by linarith)
  have g4 : √(L : ℝ) * (cost K L ρ γ / (2 * x)) ≤ x := by
    have m : (ρ + (L + K / 2) * γ) * 8 ≤ 10 * (ρ + L * γ) := by nlinarith [mul_le_mul_of_nonneg_right KL g0, mul_nonneg L0.le g0]
    have q := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ √(K : ℝ) * √L)
    rw [mul_div_assoc', div_le_iff₀ (by positivity), cost]
    linarith
  exact ⟨g1, x2, x4, g2, g3, least, by positivity, g4⟩

/-- **The whole result for clocks that gain and lose.** The law turns two clocks at one rate, up to `γ`, and it leaves the state `Φ` unchanged, up to `ρ`. Let `K` be a number of moments and `x` an error of at most `1 / 8`. Compare the clocks with `L ≥ 5 K ^ 2 / x ^ 3` marks. Let the chance that nothing is found if the difference is asked `L + K` times be at most `x ^ 4`. Let the errors be so small that `5 √(K L) (ρ + L γ) ≤ x ^ 2`. Then `Φ` is nearly a mixture of histories with `K` moments, up to `x`. -/
theorem Shaken.histories [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 8) (many : 5 * K ^ 2 / x ^ 3 ≤ L) (even : 5 * (√K * √L) * (ρ + L * γ) ≤ x ^ 2) (high : 1 - x ^ 4 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) : Nearly U a b T ω Φ K L x := by
  classical
  have g0 : 0 ≤ γ := by
    have := (norm_nonneg _).trans (h.first 0 le_rfl Fact.out Φ)
    rwa [one, mul_one] at this
  have ρ0 : 0 ≤ ρ := by
    obtain ⟨p, _, hp⟩ := rest 0 le_rfl Fact.out
    exact (norm_nonneg _).trans hp
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have L0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) many
  have hL : L ≠ 0 := by rintro rfl; exact absurd L0 (by simp)
  have hd : 0 < x / K := by positivity
  have high' : 1 - (x ^ 2) ^ 2 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2 := by rw [← pow_mul]; exact high
  obtain ⟨g1, x2, x4, g2, g3, least, c0, g4⟩ := sizes hK x0 x1 many ρ0 g0 even
  have fits : ((K : ℝ) - 1) * (x / K) + x ≤ 1 / 4 := by linarith
  have e2 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  set c := cost K L ρ γ / (2 * x) with hc
  have often := common h.toPair (K := K) (δ := x / K) one hL hd (sq_nonneg x) x0 high' c0
  set χ : Fin L → V := fun k => left a b L (mark L ^ (k : ℕ)) Φ with hχ
  set P : Fin L → Prop := fun k => Good a b (mark L ^ (k : ℕ)) K (x / K) x (χ k) ∧ c ≤ ‖χ k‖ with hP
  have w1 : ∀ k : Fin L, ‖mark L ^ (k : ℕ)‖ = 1 := fun k => by rw [norm_pow, mark_norm, one_pow]
  refine ⟨fun k => if P k then ‖χ k‖ ^ 2 else 0, fun k => mark L ^ (k : ℕ), fun k => Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω, fun k => ⟨?_, w1 k⟩, ?_, ?_, fun k pk => ?_, fun B alone apart => ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · refine le_trans ?_ often
    linarith
  · refine (Finset.sum_le_sum fun k _ => ?_).trans (h.toPair.sum_le hL one)
    split_ifs
    · exact le_rfl
    · positivity
  · have g : P k := by
      by_contra n
      exact pk (if_neg n)
    have n0 : 0 < ‖χ k‖ := norm_pos_iff.mpr g.1.some
    obtain ⟨law, clock, -⟩ := h.history one rest round hK hL (w1 k) x0.le fits (least.trans g.2) g.1
    have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr K0
    have slow : cost K L ρ γ / (2 * ‖χ k‖) ≤ x := by
      have := g.2
      rw [hc, div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ (by positivity)]
      linarith
    have small : 2 * (√(K : ℝ) * (x / K) + 2 / √K) ≤ 5 / √K := by
      have : √(K : ℝ) * (x / K) = x / √K := by
        rw [mul_div_assoc', div_eq_div_iff K0.ne' s0.ne', mul_right_comm, Real.mul_self_sqrt K0.le]
        ring
      rw [this, ← add_div, mul_div_assoc']
      gcongr
      linarith
    have cl : ∀ i, Clock (fun _ => both a b (mark L ^ (k : ℕ)) i) (Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) T ω (5 / √K) := fun i =>
      ⟨(clock i).one, (clock i).small, fun t t0 t1 => ((clock i).shows t t0 t1).trans small, (clock i).runs, (clock i).round⟩
    refine ⟨fun s t s0 sT => ?_, cl false, by simpa [both] using cl true⟩
    obtain ⟨q, q1, hq⟩ := law s t s0 sT
    exact ⟨q, q1, hq.trans slow⟩
  · have m := h.time one rest round hK hL hd (sq_nonneg x) x0 fits least high' alone apart
    have e : ∀ k : Fin L, (((if P k then ‖χ k‖ ^ 2 else 0 : ℝ) : ℝ) : ℂ) * given T (Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) = if P k then ((‖χ k‖ ^ 2 : ℝ) : ℂ) * given T (Loosely.told (both a b (mark L ^ (k : ℕ))) (found a b L (mark L ^ (k : ℕ)) Φ) K ω) 1 (fun _ => B) else 0 := fun k => by
      split_ifs
      · rfl
      · rw [Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_congr rfl fun k _ => e k]
    refine m.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith

/-- **How small the errors have to be, said without `L`.** Compare the clocks with `L = 5 K ^ 2 / x ^ 3` marks, rounded up. Then `ρ ≤ x ^ 4 / (25 K ^ 2)` and `γ ≤ x ^ 7 / (125 K ^ 4)` are enough. -/
theorem Shaken.suffices [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 8) (hL : L = ⌈5 * (K : ℝ) ^ 2 / x ^ 3⌉₊) (state : ρ ≤ x ^ 4 / (25 * K ^ 2)) (hands : γ ≤ x ^ 7 / (125 * K ^ 4)) (high : 1 - x ^ 4 ≤ ‖(ahead a b ^ (L + K)) Φ‖ ^ 2) : Nearly U a b T ω Φ K L x := by
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have K0 : (0 : ℝ) < K := by linarith
  have many : 5 * (K : ℝ) ^ 2 / x ^ 3 ≤ L := by rw [hL]; exact Nat.le_ceil _
  have L0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) many
  have x3 : x ^ 3 ≤ 1 / 512 := (pow_le_pow_left₀ x0.le x1 3).trans_eq (by norm_num)
  have few : (L : ℝ) ≤ 5.01 * K ^ 2 / x ^ 3 := by
    have c := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * (K : ℝ) ^ 2 / x ^ 3)).le
    rw [← hL] at c
    have o : 1 ≤ 0.01 * (K : ℝ) ^ 2 / x ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (L : ℝ) ≤ 5 * K ^ 2 / x ^ 3 + 0.01 * K ^ 2 / x ^ 3 := by linarith
      _ = _ := by ring
  have root : √(K : ℝ) * √L ≤ 9 / 4 * K ^ 2 / x ^ 2 := by
    rw [← Real.sqrt_mul K0.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc (K : ℝ) * L ≤ K * (5.01 * K ^ 2 / x ^ 3) := mul_le_mul_of_nonneg_left few K0.le
      _ = 5.01 * ((K : ℝ) ^ 3 * x) / x ^ 4 := by field_simp
      _ ≤ 81 / 16 * (K : ℝ) ^ 4 / x ^ 4 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (K : ℝ) ^ 3 * x ≤ K ^ 3 * K := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have p := pow_pos K0 4
        calc 5.01 * ((K : ℝ) ^ 3 * x) ≤ 5.01 * (K ^ 3 * K) := by linarith
          _ = 5.01 * (K : ℝ) ^ 4 := by ring
          _ ≤ 81 / 16 * (K : ℝ) ^ 4 := by linarith
      _ = _ := by ring
  refine h.histories one rest round hK x0 x1 many ?_ high
  have t : ρ + L * γ ≤ 2 / 25 * x ^ 4 / K ^ 2 + 1 / 2500 * x ^ 4 / K ^ 2 := by
    have : (L : ℝ) * γ ≤ 5.01 * K ^ 2 / x ^ 3 * (x ^ 7 / (125 * K ^ 4)) := (mul_le_mul_of_nonneg_left hands L0.le).trans (mul_le_mul_of_nonneg_right few (by positivity))
    calc ρ + L * γ ≤ x ^ 4 / (25 * K ^ 2) + 5.01 * K ^ 2 / x ^ 3 * (x ^ 7 / (125 * K ^ 4)) := add_le_add state this
      _ = x ^ 4 / (25 * K ^ 2) + 5.01 / 125 * x ^ 4 / K ^ 2 := by field_simp
      _ ≤ _ := by
        have : 0 ≤ x ^ 4 / (K : ℝ) ^ 2 := by positivity
        rw [show x ^ 4 / (25 * (K : ℝ) ^ 2) = 1 / 25 * (x ^ 4 / K ^ 2) by field_simp, mul_div_assoc, mul_div_assoc, mul_div_assoc]
        linarith
  calc 5 * (√(K : ℝ) * √L) * (ρ + L * γ) ≤ 5 * (√(K : ℝ) * √L) * (2 / 25 * x ^ 4 / K ^ 2 + 1 / 2500 * x ^ 4 / K ^ 2) := mul_le_mul_of_nonneg_left t (by positivity)
    _ ≤ 5 * (9 / 4 * K ^ 2 / x ^ 2) * (2 / 25 * x ^ 4 / K ^ 2 + 1 / 2500 * x ^ 4 / K ^ 2) := by gcongr
    _ = 5 * (9 / 4) * (2 / 25 + 1 / 2500) * x ^ 2 := by field_simp
    _ ≤ x ^ 2 := by nlinarith [sq_nonneg x]

end emerge

/-- **The error in `Shaken.time` can be made as small as one likes.** Let the difference of the clocks be clear for every number of steps (`ε = 0`). Fix the number `K` of moments and the wanted error `η`. Then there are `δ`, `ε'` and a number `L` of marks such that the total error is at most `η` for all clocks and states with errors `γ` and `ρ` below some `γ₀ > 0`. The order matters: first `L` is chosen, then `γ₀`. -/
theorem enough {K : ℕ} (hK : K ≠ 0) {η : ℝ} (η0 : 0 < η) : ∃ (δ ε' : ℝ) (L : ℕ) (γ₀ : ℝ), 0 < δ ∧ 0 < ε' ∧ L ≠ 0 ∧ 0 < γ₀ ∧ (K - 1) * δ + ε' ≤ 1 / 4 ∧ ∀ ρ γ, ρ ≤ γ₀ → γ ≤ γ₀ →
    4 / (L * δ ^ 2) + K / L / ε' ^ 2 + 4 * ((K - 1) * δ + ε') + √L * cost K L ρ γ ≤ η := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  set m := min (1 / 4) (η / 12) with hm
  have m0 : 0 < m := lt_min (by norm_num) (by positivity)
  have m1 : m ≤ 1 / 4 := min_le_left _ _
  have m2 : m ≤ η / 12 := min_le_right _ _
  set d := m / K with hd
  have d0 : 0 < d := div_pos m0 k0
  have dK : (K - 1) * d + d = m := by rw [hd]; field_simp; ring
  obtain ⟨L, hL⟩ := exists_nat_gt ((4 + K) / d ^ 2 / (η / 3))
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have c1 : 0 ≤ √(L : ℝ) * cost K L 1 1 := by rw [cost]; positivity
  refine ⟨d, d, L, η / 3 / (√L * cost K L 1 1 + 1), d0, d0, fun z => ?_, by positivity, by rw [dK]; exact m1, fun ρ γ r1 g1 => ?_⟩
  · rw [z, Nat.cast_zero] at L0
    exact lt_irrefl _ L0
  · set γ₀ := η / 3 / (√L * cost K L 1 1 + 1) with hγ
    have g0 : 0 ≤ γ₀ := by positivity
    have g2 : √(L : ℝ) * cost K L 1 1 * γ₀ ≤ η / 3 := by
      have : γ₀ * (√L * cost K L 1 1 + 1) = η / 3 := div_mul_cancel₀ _ (by positivity)
      linarith
    have p : √(L : ℝ) * cost K L ρ γ ≤ √L * cost K L 1 1 * γ₀ := by
      have e : √(L : ℝ) * cost K L 1 1 * γ₀ = √L * (8 * √K * (γ₀ + (L + K / 2) * γ₀)) := by rw [cost]; ring
      rw [e, cost]
      gcongr
    have q : 4 / (L * d ^ 2) + K / L / d ^ 2 = (4 + K) / d ^ 2 / L := by field_simp
    have r : (4 + K) / d ^ 2 / L ≤ η / 3 := by
      rw [div_lt_iff₀ (by positivity)] at hL
      rw [div_le_iff₀ L0]
      linarith
    rw [q, dK]
    linarith

section source

omit [CompleteSpace V] in
/-- If the law `U₀` leaves the state unchanged up to `ρ`, then the law `U` does so up to `ρ + β`. -/
theorem still {U U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {β : ℝ} {s : ℝ} (one : ‖Φ‖ = 1) (near : ∀ v, ‖U s v - U₀ s v‖ ≤ β * ‖v‖) {p : ℂ} (hp : ‖U₀ s Φ - p • Φ‖ ≤ ρ) : ‖U s Φ - p • Φ‖ ≤ ρ + β := by
  have n := near Φ
  rw [one, mul_one] at n
  have := norm_add_le (U s Φ - U₀ s Φ) (U₀ s Φ - p • Φ)
  rw [sub_add_sub_cancel] at this
  linarith

omit [CompleteSpace V] in
/-- **Where the error comes from.** Without the disturbance the law is `U₀`, and it turns the hand `c` up to `γ`. With it the law is `U`. If the two laws differ by at most `β`, then `U` turns the hand up to `γ + 2 β`. If `U₀` turns the hand exactly, `γ = 0`. -/
theorem source {U U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {c : V →L[ℂ] V} {β : ℝ} (small : ‖c‖ ≤ 1) {s : ℝ} (near : ∀ v, ‖U s v - U₀ s v‖ ≤ β * ‖v‖) (ticks : ∀ v, ‖c (U₀ s v) - turn (ω * s) • U₀ s (c v)‖ ≤ γ * ‖v‖) (v : V) : ‖c (U s v) - turn (ω * s) • U s (c v)‖ ≤ (γ + 2 * β) * ‖v‖ := by
  have cl : ∀ v, ‖c v‖ ≤ ‖v‖ := fun v => (c.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  have e : c (U s v) - turn (ω * s) • U s (c v) = (c (U₀ s v) - turn (ω * s) • U₀ s (c v)) + (c (U s v - U₀ s v) - turn (ω * s) • (U s (c v) - U₀ s (c v))) := by
    rw [map_sub, smul_sub]
    abel
  have p1 := (cl _).trans (near v)
  have p2 : ‖U s (c v) - U₀ s (c v)‖ ≤ β * ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with z | z
    · have : v = 0 := norm_eq_zero.mp z.symm
      simp [this]
    · exact (near (c v)).trans (mul_le_mul_of_nonneg_left (cl v) (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (near v)) z))
  have p3 := norm_sub_le (c (U s v - U₀ s v)) (turn (ω * s) • (U s (c v) - U₀ s (c v)))
  rw [norm_smul, turn_norm, one_mul] at p3
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [ticks v]

/-- Two clocks that run by the law `U₀` up to `γ` run by the law `U` up to `γ + 2 β`. -/
theorem Shaken.under {U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {β : ℝ} (h : Shaken U₀ a b T ω γ) (near : ∀ s, 0 ≤ s → s < T → ∀ v, ‖U s v - U₀ s v‖ ≤ β * ‖v‖) : Shaken U a b T ω (γ + 2 * β) where
  toPair := h.toPair
  first s s0 sT := source h.short (near s s0 sT) (h.first s s0 sT)
  second s s0 sT := source h.small (near s s0 sT) (h.second s s0 sT)
  runs := h.runs

/-- The law with the energy `H`: in the time `t` it does `exp (-i t H)`. -/
noncomputable def run {H : V →L[ℂ] V} (hH : IsSelfAdjoint H) (t : ℝ) : V ≃ₗᵢ[ℂ] V :=
  unitary.linearIsometryEquiv ⟨NormedSpace.exp ℂ (t • (-Complex.I) • H), NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℂ (by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hH.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_trivial, neg_smul, smul_neg, neg_neg])⟩

theorem run_eq {H : V →L[ℂ] V} (hH : IsSelfAdjoint H) (t : ℝ) (v : V) : run hH t v = NormedSpace.exp ℝ (t • (-Complex.I) • H) v := by
  rw [← NormedSpace.exp_eq_exp ℂ ℝ]
  rfl

/-- **A weak disturbance changes the law little.** -/
theorem disturbed {H W : V →L[ℂ] V} (hH : IsSelfAdjoint H) (hW : IsSelfAdjoint W) (t : ℝ) (v : V) : ‖run (hH.add hW) t v - run hH t v‖ ≤ |t| * ‖W‖ * ‖v‖ := by
  set X := (-Complex.I) • H with hX
  set Y := (-Complex.I) • (H + W) with hY
  have n1 : ∀ {G : V →L[ℂ] V} (hG : IsSelfAdjoint G) (s : ℝ), ‖NormedSpace.exp ℝ (s • (-Complex.I) • G)‖ ≤ 1 := fun hG s =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [← run_eq hG, LinearIsometryEquiv.norm_map, one_mul]
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • -X) * NormedSpace.exp ℝ (s • Y)) (NormedSpace.exp ℝ (s • -X) * (Y - X) * NormedSpace.exp ℝ (s • Y)) s := fun s => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y s)
    convert h1 using 1
    noncomm_ring
  have back : ∀ s : ℝ, NormedSpace.exp ℝ (s • -X) = NormedSpace.exp ℝ ((-s) • (-Complex.I) • H) := fun s => by rw [smul_neg, neg_smul]
  have dn : ∀ s : ℝ, ‖NormedSpace.exp ℝ (s • -X) * (Y - X) * NormedSpace.exp ℝ (s • Y)‖ ≤ ‖W‖ := fun s => by
    have w : ‖Y - X‖ = ‖W‖ := by rw [hY, hX, ← smul_sub, add_sub_cancel_left, norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [← w]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (n1 (hH.add hW) s)).trans ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)))
    rw [back]
    exact n1 hH _
  have m := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun s _ => (d s).hasDerivWithinAt) (fun s _ => dn s) (Set.mem_univ 0) (Set.mem_univ t)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, sub_zero, Real.norm_eq_abs] at m
  have inv : NormedSpace.exp ℝ (t • X) * NormedSpace.exp ℝ (t • -X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
    rw [smul_neg]
    exact (Commute.refl _).neg_right
  have e : NormedSpace.exp ℝ (t • Y) - NormedSpace.exp ℝ (t • X) = NormedSpace.exp ℝ (t • X) * (NormedSpace.exp ℝ (t • -X) * NormedSpace.exp ℝ (t • Y) - 1) := by
    rw [mul_sub, ← mul_assoc, inv, one_mul, mul_one]
  rw [run_eq, run_eq, ← ContinuousLinearMap.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [e, mul_comm |t|]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n1 hH t)).trans m)
/-- **The error of two clocks that are weakly disturbed.** By the energy `H` alone both clocks run evenly. A disturbance `W` is added: it may act between the clocks, or between them and everything else. Then the error during the stretch `T` is at most `2 T ‖W‖`. Both energies are bounded here. -/
theorem weak {H W : V →L[ℂ] V} (hH : IsSelfAdjoint H) (hW : IsSelfAdjoint W) (h : Two (run hH) a b ω) (T : ℝ) : Shaken (run (hH.add hW)) a b T ω (2 * (T * ‖W‖)) := by
  have := (even h T).under (U := run (hH.add hW)) (β := T * ‖W‖) fun s s0 sT v => (disturbed hH hW s v).trans (by rw [abs_of_nonneg s0]; gcongr)
  rwa [zero_add] at this

end source

#print axioms left_eq
#print axioms lengths
#print axioms left_le
#print axioms common
#print axioms even
#print axioms Shaken.back_ticks
#print axioms Shaken.steady
#print axioms Shaken.steady_pow
#print axioms Shaken.step
#print axioms Shaken.rest
#print axioms Shaken.rest_average
#print axioms Shaken.loose
#print axioms Shaken.history
#print axioms Shaken.time
#print axioms sizes
#print axioms Shaken.histories
#print axioms Shaken.suffices
#print axioms enough
#print axioms still
#print axioms source
#print axioms Shaken.under
#print axioms run_eq
#print axioms disturbed
#print axioms weak
end Meddled
