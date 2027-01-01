import Counted
import Waveclocks

/- **Counting the quanta of two waves sets them together as clocks.** This is `Counted` for a quantum field in a box. The two hands are made from the field: each takes one quantum out of one of two waves of one frequency (`Waveclocks.hand`, `Waveclocks.pair`). The quanta are counted behind a half mirror with `L ≥ 3` settings (`Counted.mirror`). "Enough quanta" is said as in `Waveclocks.light`, by the chance of the patterns that have too few. -/
namespace Countedlight
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched Stored ContinuousLinearMap MeasureTheory Waveclocks Counted

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ω : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- The chance that both hands can make `m` steps is the chance that each of the two waves has at least `m` quanta. -/
theorem both_enough (j k : κ) (m : ℕ) (f : Field κ W) : ‖(hand (W := W) j ^ m * hand (W := W) k ^ m) f‖ ^ 2 = chance {n | m • (Finsupp.single j 1 + Finsupp.single k 1) ≤ n} f := by
  have z : ∀ q : κ →₀ ℕ, Alien 0 q := fun q i => Or.inl rfl
  have z' : ∀ q : κ →₀ ℕ, Alien q (m • 0) := fun q i => Or.inr (by simp)
  rw [hand, hand, swap_pow (z _), swap_pow (z _), swap_mul (z' _), swap_norm, smul_add]

/-- The hands of two different waves do not disturb each other. No law and no frequency is needed for this. -/
theorem hands {j k : κ} (jk : j ≠ k) : Pair (hand (W := W) j) (hand (W := W) k) := by
  have z : ∀ q : κ →₀ ℕ, Alien 0 q := fun q i => Or.inl rfl
  have a : Alien (Finsupp.single j 1) (Finsupp.single k 1) := fun i => by
    by_cases e : j = i
    · right; subst e; exact Finsupp.single_eq_of_ne jk
    · left; exact Finsupp.single_eq_of_ne (Ne.symm e)
  exact ⟨swap_small _ _, swap_small _ _, (swap_com (z _) (z _).symm).eq, by rw [hand, swap_star]; exact (swap_com a (z _)).eq⟩

/-- Everything in the rest of the universe commutes with both hands. -/
theorem beside_hand (B : W →L[ℂ] W) (k : κ) : beside (κ := κ) B * hand k = hand k * beside B := (beside_swap B 0 (Finsupp.single k 1)).eq

/-- An exchange of quanta that puts nothing into the wave `k` commutes with the hand of this wave. -/
theorem aside_hand {p : κ →₀ ℕ} (q : κ →₀ ℕ) {k : κ} (hp : Alien p (Finsupp.single k 1)) : swap (W := W) p q * hand k = hand k * swap p q := (swap_com hp fun _ => Or.inr rfl).eq

/-- **The exact statement in a field.** The universe is a field and any rest. Take two different waves `j` and `k`. Let each of them have at least `r + 1` quanta in the state `Φ`, for sure. Count `r` quanta behind a half mirror with `L ≥ 3` settings, each setting with the same chance. The hand of a wave takes one quantum out of it and does nothing else. One count with the setting `i` and a port does `(hand j ± conj (mark L ^ i) • hand k) / (2 √L)` to the state.

Then the chances of all records add up to the squared length of `Φ`. The hand of the wave `k` does to what is left the same as the hand of the wave `j` times `guess (mirror L) s`, up to `3 / r` in the mean square, and this is an equation. With the turn `aim (guess (mirror L) s)` of size one it holds up to `12 / r`. Everything that commutes with both hands shows the same before the count and on average after it. No law is used. -/
theorem light_counted {j k : κ} (jk : j ≠ k) {L : ℕ} (hL : 3 ≤ L) {r : ℕ} (hr : r ≠ 0) {Φ : Field κ W} (quanta : chance {n | ¬ (r + 1) • (Finsupp.single j 1 + Finsupp.single k 1) ≤ n} Φ = 0) :
    ∑ s : Fin r → Fin L × Bool, ‖gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ‖ ^ 2 = ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → Fin L × Bool, ‖hand (W := W) k (gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ) - guess (mirror L) s • hand (W := W) j (gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ)‖ ^ 2 = 3 / r * ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → Fin L × Bool, ‖hand (W := W) k (gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ) - aim (guess (mirror L) s) • hand (W := W) j (gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ)‖ ^ 2 ≤ 12 / r * ‖Φ‖ ^ 2 ∧
    ∀ B : Field κ W →L[ℂ] Field κ W, B * hand (W := W) j = hand j * B → B * hand (W := W) k = hand k * B → ∑ s : Fin r → Fin L × Bool, ⟪gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ, B (gone (hand (W := W) j) (hand (W := W) k) (mirror L) r s Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
  refine mirror_counted hL (hands jk) hr ?_
  have e := both_enough j k (r + 1) Φ
  have := chance_not {n | (r + 1) • (Finsupp.single j 1 + Finsupp.single k 1) ≤ n} Φ
  rw [Set.compl_setOf, quanta, add_zero] at this
  rw [this] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- **Every unchanging state of a field with enough quanta becomes a mixture of histories when quanta are counted.** The universe is a field and any rest, with the law `law ω R`. Take two different waves `j` and `k` of one frequency that is not zero. Let the state `Φ` have the length one and never change. Let `K` be a number of moments and `x` an error of at most `1 / 4`. Count `r ≥ 5 K ^ 2 / x ^ 3` quanta behind a half mirror with `L ≥ 3` settings. Except with a chance of at most `x ^ 4 / (64 K ^ 2)`, let each of the two waves have at least `r + K` quanta.

Then `Φ` is a mixture of histories with `K` moments, up to `x`, in the sense of `Counted.Blend`: one history for each record, they follow the law, and in each of them both hands show the same time once the second is set back by a turn that the record gives. No clock is assumed, and no agreement of the two waves. The hands are made from the field. -/
theorem light_histories {T : ℝ} [Fact (0 < T)] (R : ℝ → W ≃ₗᵢ[ℂ] W) {j k : κ} (jk : j ≠ k) (same : ω j = ω k) (runs : ω j ≠ 0) {L : ℕ} (hL : 3 ≤ L) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ c : ℂ, law ω R t Φ = c • Φ) (round : ∃ m : ℤ, -ω j * T = 2 * Real.pi * m) {K r : ℕ} (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ r)
    (quanta : chance {n | ¬ (r + K) • (Finsupp.single j 1 + Finsupp.single k 1) ≤ n} Φ ≤ x ^ 4 / (64 * K ^ 2)) :
    Blend (law ω R) (hand (W := W) j) (hand (W := W) k) T (-ω j) Φ K (Fin r → Fin L × Bool) x := by
  refine mirror_histories hL (pair R jk same runs) one rest round hK x0 x1 many ?_
  rw [both_enough]
  have := chance_not {n | (r + K) • (Finsupp.single j 1 + Finsupp.single k 1) ≤ n} Φ
  rw [one, one_pow, Set.compl_setOf] at this
  linarith

#print axioms both_enough
#print axioms hands
#print axioms beside_hand
#print axioms aside_hand
#print axioms light_counted
#print axioms light_histories
end Countedlight
