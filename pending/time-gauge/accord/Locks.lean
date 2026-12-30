import Forced
import Dicke
import Drifts

/- **Exchange against gravity.** The clocks have two levels, and gravity between them gives every set of `n` quanta its own energy, spread over a range `σ`. Without exchange, a universe without change has no time by `Drifts`. If the clocks also pass quanta to each other with the strength `J / N`, then the state with the lowest energy has a time as soon as `J` is large compared to `σ / N`. -/
namespace Locks
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Mostly Forced Dicke ContinuousLinearMap

variable {N : ℕ}

/-- The energy that belongs to each set of quanta. -/
noncomputable def diag (F : Finset (Fin N) → ℝ) : Pairs N →L[ℂ] Pairs N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ψ => WithLp.toLp 2 fun s => (F s : ℂ) * Ψ s
      map_add' := fun Ψ Φ => by ext s; simp [mul_add]
      map_smul' := fun c Ψ => by ext s; simp; ring }

theorem diag_apply (F : Finset (Fin N) → ℝ) (Ψ : Pairs N) (s : Finset (Fin N)) : diag F Ψ s = (F s : ℂ) * Ψ s := rfl

theorem diag_mean (F : Finset (Fin N) → ℝ) (Ψ : Pairs N) : (⟪Ψ, diag F Ψ⟫_ℂ).re = ∑ s, F s * ‖Ψ s‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ⟪Ψ s, diag F Ψ s⟫_ℂ = ((F s * ‖Ψ s‖ ^ 2 : ℝ) : ℂ) := by
    rw [diag_apply, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [this, Complex.ofReal_re]

/-- With `n` quanta the mean energy lies between the lowest and the highest one. -/
theorem between {F : Finset (Fin N) → ℝ} {n : ℕ} {e σ : ℝ} (hF : ∀ s, s.card = n → e ≤ F s ∧ F s ≤ e + σ) {Ψ : Pairs N} (one : ‖Ψ‖ = 1) (hn : Ψ ∈ level N n) :
    e ≤ (⟪Ψ, diag F Ψ⟫_ℂ).re ∧ (⟪Ψ, diag F Ψ⟫_ℂ).re ≤ e + σ := by
  have s1 : ∑ s, ‖Ψ s‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, one, one_pow]
  have c : ∀ x : ℝ, x = ∑ s, x * ‖Ψ s‖ ^ 2 := fun x => by rw [← Finset.mul_sum, s1, mul_one]
  rw [diag_mean]
  constructor
  · conv_lhs => rw [c e]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : s.card = n
    · exact mul_le_mul_of_nonneg_right (hF s h).1 (by positivity)
    · rw [hn s h]; simp
  · conv_rhs => rw [c (e + σ)]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : s.card = n
    · exact mul_le_mul_of_nonneg_right (hF s h).2 (by positivity)
    · rw [hn s h]; simp

/-- The energy of all sets together with the energy of the exchange. -/
noncomputable def total (F : Finset (Fin N) → ℝ) (J : ℝ) : Pairs N →L[ℂ] Pairs N := diag F + exchange low J

/-- **Exchange wins against gravity at low energy.** Take any state with `n` quanta whose energy is not higher than that of the state in which all sets have the same amplitude. The state with the lowest energy is one of these. Its pairs agree at least with `n (N - n + 1) / N² - σ / (J N)`. -/
theorem agrees {F : Finset (Fin N) → ℝ} {n : ℕ} (hn : n ≤ N) (hN : 0 < N) {e σ J : ℝ} (hJ : 0 < J) (hF : ∀ s, s.card = n → e ≤ F s ∧ F s ≤ e + σ) {Ψ : Pairs N} (one : ‖Ψ‖ = 1)
    (hΨ : Ψ ∈ level N n) (low' : (⟪Ψ, total F J Ψ⟫_ℂ).re ≤ (⟪together N n, total F J (together N n)⟫_ℂ).re) :
    n * (N - n + 1) / (N : ℝ) ^ 2 - σ / (J * N) ≤ accord low Ψ := by
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have a := (between hF one hΨ).1
  have b := (between hF (together_one hn) (together_mem n)).2
  rw [total, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, price, price, Fintype.card_fin, agree hn hN] at low'
  have : J * N * (n * (N - n + 1) / (N : ℝ) ^ 2 - σ / (J * N)) ≤ J * N * accord low Ψ := by
    have e : J * N * (n * (N - n + 1) / (N : ℝ) ^ 2 - σ / (J * N)) = J * N * (n * (N - n + 1) / (N : ℝ) ^ 2) - σ := by field_simp
    rw [e]
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- A state with a fixed number of quanta does not change if the quanta are only counted. -/
theorem counted {n : ℕ} {ω : ℝ} (hω : ω ≠ 0) {Ψ : Pairs N} (one : ‖Ψ‖ = 1) (hΨ : Ψ ∈ level N n) : Timeless (Dicke.go (N := N) ω) low ω Ψ where
  one := one
  rest t := ⟨turn (ω * t * n), by
    ext s
    rw [Dicke.go, spin_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases c : s.card = n
    · rw [c]
    · rw [hΨ s c]; simp⟩
  small := low_small
  separate := separate
  ticks t i v := by
    ext s
    rw [PiLp.smul_apply, low_apply, Dicke.go, spin_apply, spin_apply, low_apply, smul_eq_mul]
    split_ifs with c
    · simp
    · rw [Finset.card_insert_of_notMem c, ← mul_assoc, ← turn_add]
      push_cast
      congr 2
      ring
  runs := hω

/-- **Then there is a time in spite of gravity.** The state is an equal sum of `K` moments, and the clocks point at the moment. -/
theorem time {F : Finset (Fin N) → ℝ} {n : ℕ} (hn : n ≤ N) (hN : 0 < N) {e σ J : ℝ} (hJ : 0 < J) (hF : ∀ s, s.card = n → e ≤ F s ∧ F s ≤ e + σ) {Ψ : Pairs N} (one : ‖Ψ‖ = 1)
    (hΨ : Ψ ∈ level N n) (low' : (⟪Ψ, total F J Ψ⟫_ℂ).re ≤ (⟪together N n, total F J (together N n)⟫_ℂ).re) {K : ℕ} (hK : K ≠ 0)
    (hc : (K - 1 : ℝ) / N < n * (N - n + 1) / (N : ℝ) ^ 2 - σ / (J * N)) :
    Orthonormal ℂ (fun k : Fin K => moment low Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment low Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(accord low Ψ - (K - 1) / N) ≤ s ∧ ∀ θ, ⟪moment low Ψ K θ, mean low (moment low Ψ K θ)⟫_ℂ = s * turn θ := by
  have g := agrees hn hN hJ hF one hΨ low'
  obtain ⟨h1, h2, -, h3⟩ := (counted one_ne_zero one hΨ).emerges hK (by rw [Fintype.card_fin]; exact hc.trans_le g)
  rw [Fintype.card_fin] at h3
  exact ⟨h1, h2, h3⟩

#print axioms diag_apply
#print axioms diag_mean
#print axioms between
#print axioms agrees
#print axioms counted
#print axioms time
end Locks

#print axioms Locks.between
#print axioms Locks.agrees
#print axioms Locks.counted
#print axioms Locks.time
