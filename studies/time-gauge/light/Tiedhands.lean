import Tiedsplit
import Tiedclocks

/- **In the shared states the two hands are tied.** The states of `Tiedsplit` share the quanta of one wave between two waves. Ask both waves for their angles `α` and `β`, over all numbers of quanta at once. Then the mean of `cos (α - β)` is at least `2 c s (1 - U)`, where `U` is the mean of one over the number of quanta and one more (`hands_tied`). For equal shares this is `1 - U` (`equal_tied`). So if few quanta are unlikely, the two angles are almost always almost equal. This question is not the one of `Clocksagree`: it has no blocks, and its answers do not exclude each other. Nothing is proved here about the marks in blocks, and nothing about each hand alone. -/
namespace Tiedhands
open ContinuousLinearMap Blocks Blockforce Anyrest Commonhands Clocksagree Tiedsplit
open OneTime (turn)
open scoped InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The weight of the level `N` in the mean of `cos (α - β)`: the amplitudes to have one quantum more in the first wave and one quantum more in the second one, multiplied and added up over all ways to share `N` quanta. -/
noncomputable def tie (c s : ℝ) (N : ℕ) : ℝ := ∑ p ∈ Finset.antidiagonal N, share c s (p.1 + 1) p.2 * share c s p.1 (p.2 + 1)

/-- Two neighbouring ways to share the quanta have amplitudes of the same sign, and their product is not much less than the chance of the way between them. -/
theorem share_tie {c s : ℝ} (cs : 0 ≤ c * s) (m n : ℕ) :
    0 ≤ share c s (m + 1) n * share c s m (n + 1) ∧ 2 * (c * s) * ((m : ℝ) + n + 1) * share c s m n ^ 2 ≤ ((m : ℝ) + n + 2) * (share c s (m + 1) n * share c s m (n + 1)) := by
  have h1 := share_first c s m n
  have h2 := share_second c s m n
  have r1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  have r2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  have r3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + n + 1)
  have p1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have p2 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have key : (√((m : ℝ) + 1) * √((n : ℝ) + 1)) * (share c s (m + 1) n * share c s m (n + 1)) = c * s * (((m : ℝ) + n + 1) * share c s m n ^ 2) := by
    linear_combination (√((n : ℝ) + 1) * share c s m (n + 1)) * h1 + (c * (√((m : ℝ) + n + 1) * share c s m n)) * h2 + (c * s * share c s m n ^ 2) * r3
  have ab0 : 0 ≤ share c s (m + 1) n * share c s m (n + 1) := by
    refine (mul_nonneg_iff_of_pos_left (mul_pos p1 p2)).mp ?_
    rw [key]
    positivity
  refine ⟨ab0, ?_⟩
  have am : 2 * (√((m : ℝ) + 1) * √((n : ℝ) + 1)) ≤ (m : ℝ) + n + 2 := by nlinarith [sq_nonneg (√((m : ℝ) + 1) - √((n : ℝ) + 1))]
  have := mul_le_mul_of_nonneg_right am ab0
  linarith

/-- The weight of each level is between `2 c s (N + 1) / (N + 2)` and one. -/
theorem tie_level {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (cs : 0 ≤ c * s) (N : ℕ) : 2 * (c * s) * (((N : ℝ) + 1) / ((N : ℝ) + 2)) ≤ tie c s N ∧ tie c s N ≤ 1 := by
  constructor
  · have each : ∀ p ∈ Finset.antidiagonal N, 2 * (c * s) * (((N : ℝ) + 1) / ((N : ℝ) + 2)) * share c s p.1 p.2 ^ 2 ≤ share c s (p.1 + 1) p.2 * share c s p.1 (p.2 + 1) := fun p hp => by
      have eN : (p.1 : ℝ) + p.2 = N := by exact_mod_cast Finset.mem_antidiagonal.mp hp
      have k := (share_tie cs p.1 p.2).2
      rw [eN] at k
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have := Finset.sum_le_sum each
    rwa [← Finset.mul_sum, share_sum hcs, mul_one] at this
  · have a1 : ∑ p ∈ Finset.antidiagonal N, share c s (p.1 + 1) p.2 ^ 2 ≤ 1 := by
      have := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p => share c s p.1 p.2 ^ 2)
      rw [share_sum hcs] at this
      have := sq_nonneg (share c s 0 (N + 1))
      linarith
    have a2 : ∑ p ∈ Finset.antidiagonal N, share c s p.1 (p.2 + 1) ^ 2 ≤ 1 := by
      have := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p => share c s p.1 p.2 ^ 2)
      rw [share_sum hcs] at this
      have := sq_nonneg (share c s (N + 1) 0)
      linarith
    have each : ∀ p ∈ Finset.antidiagonal N, share c s (p.1 + 1) p.2 * share c s p.1 (p.2 + 1) ≤ (share c s (p.1 + 1) p.2 ^ 2 + share c s p.1 (p.2 + 1) ^ 2) / 2 := fun p _ => by
      nlinarith [sq_nonneg (share c s (p.1 + 1) p.2 - share c s p.1 (p.2 + 1))]
    have := Finset.sum_le_sum each
    rw [← Finset.sum_div, Finset.sum_add_distrib] at this
    rw [tie]
    linarith

/-- The states with one quantum more in the first wave and with one quantum more in the second one. -/
theorem split_inner (c s : ℝ) (χ : ℕ → W) (m n : ℕ) : (⟪split c s χ (m + 1) n, split c s χ m (n + 1)⟫_ℂ).re = share c s (m + 1) n * share c s m (n + 1) * ‖χ (m + n + 1)‖ ^ 2 := by
  have e : (⟪χ (m + n + 1), χ (m + n + 1)⟫_ℂ).re = ‖χ (m + n + 1)‖ ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (χ (m + n + 1))
    simpa using this
  rw [split, split, show m + 1 + n = m + n + 1 by omega, show m + (n + 1) = m + n + 1 by omega, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, e]

/-- **In the shared states the two hands are tied.** `χ` is any state of one wave and the rest with the length one, and its quanta are shared between two waves with amplitudes `c` and `s` of the same sign. Ask both waves for their angles `α` and `β` over all numbers of quanta at once. The mean of `cos (α - β)` is the sum `T` of the real parts of the products of the states with one quantum more in the first wave and with one quantum more in the second one. It is at least `2 c s (1 - U)` and at most one, where `U` is the mean of one over the number of quanta and one more. -/
theorem hands_tied {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (cs : 0 ≤ c * s) {χ : ℕ → W} (one : HasSum (fun n => ‖χ n‖ ^ 2) 1) {U : ℝ} (hU : HasSum (fun n : ℕ => ‖χ n‖ ^ 2 / ((n : ℝ) + 1)) U) :
    ∃ T : ℝ, HasSum (fun p : ℕ × ℕ => (⟪split c s χ (p.1 + 1) p.2, split c s χ p.1 (p.2 + 1)⟫_ℂ).re) T ∧ 2 * (c * s) * (1 - U) ≤ T ∧ T ≤ 1 := by
  have up := (hasSum_nat_add_iff' 1).mpr one
  have sm : Summable fun N : ℕ => tie c s N * ‖χ (N + 1)‖ ^ 2 :=
    up.summable.of_nonneg_of_le (fun N => mul_nonneg (le_trans (by positivity) (tie_level hcs cs N).1) (sq_nonneg _)) fun N => mul_le_of_le_one_left (sq_nonneg _) (tie_level hcs cs N).2
  refine ⟨∑' N : ℕ, tie c s N * ‖χ (N + 1)‖ ^ 2, ?_, ?_, ?_⟩
  · have k := by_levels (w := fun m n => share c s (m + 1) n * share c s m (n + 1)) (g := tie c s) (a := fun N => ‖χ (N + 1)‖ ^ 2) (fun m n => (share_tie cs m n).1) (fun N => rfl) (fun N => sq_nonneg _) sm.hasSum
    rw [show (fun p : ℕ × ℕ => (⟪split c s χ (p.1 + 1) p.2, split c s χ p.1 (p.2 + 1)⟫_ℂ).re) = fun p => share c s (p.1 + 1) p.2 * share c s p.1 (p.2 + 1) * ‖χ (p.1 + p.2 + 1)‖ ^ 2 from funext fun p => split_inner c s χ p.1 p.2]
    exact k
  · have low := ((hasSum_nat_add_iff' 1).mpr (one.sub hU)).mul_left (2 * (c * s))
    have first : ∑ i ∈ Finset.range 1, (‖χ i‖ ^ 2 - ‖χ i‖ ^ 2 / ((i : ℝ) + 1)) = 0 := by simp
    rw [first, sub_zero] at low
    refine hasSum_le (fun N => ?_) low sm.hasSum
    have k := mul_le_mul_of_nonneg_right (tie_level hcs cs N).1 (sq_nonneg ‖χ (N + 1)‖)
    have e : 2 * (c * s) * (‖χ (N + 1)‖ ^ 2 - ‖χ (N + 1)‖ ^ 2 / (((N + 1 : ℕ) : ℝ) + 1)) = 2 * (c * s) * (((N : ℝ) + 1) / ((N : ℝ) + 2)) * ‖χ (N + 1)‖ ^ 2 := by
      push_cast
      field_simp
      ring
    rw [e]
    exact k
  · refine le_trans (hasSum_le (fun N => mul_le_of_le_one_left (sq_nonneg _) (tie_level hcs cs N).2) sm.hasSum up) ?_
    have : 0 ≤ ∑ i ∈ Finset.range 1, ‖χ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith

/-- **With equal shares the mean of `cos (α - β)` is at least `1 - U`.** So if the one wave has many quanta, with a small chance for few of them, the two hands show almost the same angle. -/
theorem equal_tied {c : ℝ} (hc : c ^ 2 + c ^ 2 = 1) {χ : ℕ → W} (one : HasSum (fun n => ‖χ n‖ ^ 2) 1) {U : ℝ} (hU : HasSum (fun n : ℕ => ‖χ n‖ ^ 2 / ((n : ℝ) + 1)) U) :
    ∃ T : ℝ, HasSum (fun p : ℕ × ℕ => (⟪split c c χ (p.1 + 1) p.2, split c c χ p.1 (p.2 + 1)⟫_ℂ).re) T ∧ 1 - U ≤ T ∧ T ≤ 1 := by
  obtain ⟨T, h, low, high⟩ := hands_tied hc (mul_self_nonneg c) one hU
  refine ⟨T, h, ?_, high⟩
  have e : 2 * (c * c) = 1 := by linear_combination hc
  rwa [e, one_mul] at low

/-- **One question to two waves of the same frequency, for states that exist.** The matter has finitely many independent states, any energy `h` and any coupling `d`, and two waves of the same frequency act on it by `l c d` and `l s d`. For every small enough strength `l` of single quanta take the state of `Tiedsplit.there_are` and any number `L ≥ G / l` of marks on both dials. Ask both waves once. Then the answers `(p + k, q + k)`, counted round the dial, leave the matter in the states of one story at the times `k τ`, where `τ = 2 π / (f L)` is the time of one mark. The squares of all errors add up to at most `(k τ) ^ 2 · 48 ‖d‖ ^ 2 l ^ 2 L`. With `L` next to `G / l` this is about `(k τ) ^ 2 · 48 ‖d‖ ^ 2 G l`, and it goes to zero with `l` for every fixed time `k τ`. -/
theorem tied_question [CompleteSpace W] [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h : W →L[ℂ] W} (self : adjoint h = h) (d : W →L[ℂ] W) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Goes R ∧ ∃ l₀ G : ℝ, 0 < l₀ ∧ 0 < G ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (χ : ℕ → W), Rests f R ((l : ℂ) • d) E χ ∧ ∀ L : ℕ, G / l ≤ L →
      ∃ s₁ s₂, 0 < s₁ ∧ s₁ ≤ L ∧ 0 < s₂ ∧ s₂ ≤ L ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
        (∀ i j p q, Story f f R ((l : ℂ) • ((c : ℂ) • d)) ((l : ℂ) • ((s : ℂ) • d)) E (split c s χ) (start s₁ L (i + 1)) L (start s₂ L (j + 1)) L (angle L p) (angle L q) (ψ i j p q)) ∧
        ∀ I J k : ℕ,
          ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range L,
            ‖turn (-E * (k * (2 * Real.pi / (f * L)))) • shown (start s₁ L (i + 1)) L (start s₂ L (j + 1)) L (split c s χ) (angle L ((p + k) % L)) (angle L ((q + k) % L)) - ψ i j p q (k * (2 * Real.pi / (f * L)))‖ ^ 2 ≤ (k * (2 * Real.pi / (f * L))) ^ 2 * (48 * ‖d‖ ^ 2 * l ^ 2 * L) := by
  obtain ⟨R, law, -, l₀, G, l00, G0, all⟩ := there_are f0 self d hcs
  refine ⟨R, law, l₀, G, l00, G0, fun l l0 le => ?_⟩
  obtain ⟨E, TA, TB, χ, r, both, meanA, meanB, strongA, strongB⟩ := all l l0 le
  refine ⟨E, χ, r, fun L hL => ?_⟩
  have Lr : (0 : ℝ) < L := lt_of_lt_of_le (div_pos G0 l0) hL
  have L0 : 0 < L := by exact_mod_cast Lr
  obtain ⟨s₁, s₂, a1, a2, a3, a4, ψ, story, near⟩ := Tiedclocks.equal_question f0 law both meanA meanB L0
  refine ⟨s₁, s₂, a1, a2, a3, a4, ψ, story, fun I J k => (near I J k).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  have bigL : G ≤ L * l := (div_le_iff₀ l0).mp hL
  have G2 : G ^ 2 ≤ (L * l) ^ 2 := pow_le_pow_left₀ G0.le bigL 2
  have l2 : 0 < l ^ 2 := by positivity
  have tA : TA ≤ (L : ℝ) ^ 2 := le_of_mul_le_mul_left (by linarith [mul_pow (L : ℝ) l 2] : l ^ 2 * TA ≤ l ^ 2 * (L : ℝ) ^ 2) l2
  have tB : TB ≤ (L : ℝ) ^ 2 := le_of_mul_le_mul_left (by linarith [mul_pow (L : ℝ) l 2] : l ^ 2 * TB ≤ l ^ 2 * (L : ℝ) ^ 2) l2
  have dA : 2 * TA / L ≤ 2 * L := by rw [div_le_iff₀ Lr]; linarith
  have dB : 2 * TB / L ≤ 2 * L := by rw [div_le_iff₀ Lr]; linarith
  have nA : ‖(l : ℂ) • ((c : ℂ) • d)‖ ^ 2 = l ^ 2 * c ^ 2 * ‖d‖ ^ 2 := by rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mul_assoc]
  have nB : ‖(l : ℂ) • ((s : ℂ) • d)‖ ^ 2 = l ^ 2 * s ^ 2 * ‖d‖ ^ 2 := by rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mul_assoc]
  rw [nA, nB]
  have hA : l ^ 2 * c ^ 2 * ‖d‖ ^ 2 * (L + 2 * TA / L) ≤ l ^ 2 * c ^ 2 * ‖d‖ ^ 2 * (3 * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : l ^ 2 * s ^ 2 * ‖d‖ ^ 2 * (L + 2 * TB / L) ≤ l ^ 2 * s ^ 2 * ‖d‖ ^ 2 * (3 * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc 16 * (l ^ 2 * c ^ 2 * ‖d‖ ^ 2 * (L + 2 * TA / L) + l ^ 2 * s ^ 2 * ‖d‖ ^ 2 * (L + 2 * TB / L)) ≤ 16 * (l ^ 2 * c ^ 2 * ‖d‖ ^ 2 * (3 * L) + l ^ 2 * s ^ 2 * ‖d‖ ^ 2 * (3 * L)) := by linarith
    _ = 48 * ‖d‖ ^ 2 * l ^ 2 * L := by linear_combination (48 * l ^ 2 * ‖d‖ ^ 2 * L) * hcs

#print axioms share_tie
#print axioms tie_level
#print axioms split_inner
#print axioms hands_tied
#print axioms equal_tied
#print axioms tied_question
end Tiedhands
