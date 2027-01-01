import OneTime

/- **From measured differences to a time.** What we can measure is how much the readings of two clocks differ. Here this scatter is the only number that is used. It fixes the agreement of the clocks exactly, and with it how far a single clock is from the common time. -/
namespace Scatter
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The scatter: the mean square of the difference between two hands, on average over all pairs of clocks. For dials with sharp angles, the difference of two hands is at most the difference of the two angles. -/
noncomputable def scatter (a : ι → V →L[ℂ] V) (Ψ : V) : ℝ := (∑ i, ∑ j, ‖a i Ψ - a j Ψ‖ ^ 2) / (Fintype.card ι : ℝ) ^ 2

/-- How far the single clocks are from the average hand: the mean square, on average over all clocks. -/
noncomputable def off (a : ι → V →L[ℂ] V) (Ψ : V) : ℝ := (∑ i, ‖a i Ψ - mean a Ψ‖ ^ 2) / Fintype.card ι

theorem scatter_nonneg (a : ι → V →L[ℂ] V) (Ψ : V) : 0 ≤ scatter a Ψ := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem square (x y : V) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re := by
  have := @norm_sub_sq ℂ _ _ _ _ x y
  simp only [RCLike.re_to_complex] at this
  linarith

/-- **The scatter of the pairs is the agreement of the pairs.** If every clock always shows something, so that its hand has length one, then the agreement is one minus half of the scatter. This is exact. -/
theorem agreement [Nonempty ι] (a : ι → V →L[ℂ] V) (Ψ : V) (full : ∀ i, ‖a i Ψ‖ = 1) : accord a Ψ = 1 - scatter a Ψ / 2 := by
  have p : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∑ i, ∑ j, ‖a i Ψ - a j Ψ‖ ^ 2 = 2 * (Fintype.card ι : ℝ) ^ 2 - 2 * ∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re := by
    simp only [square, full, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [scatter, accord, e]
  field_simp
  ring

/-- **A single clock is as near to the common time as this scatter says.** The mean square distance of the clocks from the average hand is half of the scatter of the pairs. -/
theorem half [Nonempty ι] (a : ι → V →L[ℂ] V) (Ψ : V) : off a Ψ = scatter a Ψ / 2 := by
  have p : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have m : ∑ i, (⟪a i Ψ, mean a Ψ⟫_ℂ).re = Fintype.card ι * accord a Ψ := by
    have : ∀ i, (⟪a i Ψ, mean a Ψ⟫_ℂ).re = (Fintype.card ι : ℝ)⁻¹ * ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re := fun i => by
      rw [mean_apply, inner_smul_right, inner_sum, show ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, accord]
    field_simp
  have l : ∑ i, ‖a i Ψ - mean a Ψ‖ ^ 2 = ∑ i, ‖a i Ψ‖ ^ 2 - Fintype.card ι * accord a Ψ := by
    simp only [square, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, m, mean_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have r : ∑ i, ∑ j, ‖a i Ψ - a j Ψ‖ ^ 2 = 2 * Fintype.card ι * ∑ i, ‖a i Ψ‖ ^ 2 - 2 * ((Fintype.card ι : ℝ) ^ 2 * accord a Ψ) := by
    have : (Fintype.card ι : ℝ) ^ 2 * accord a Ψ = ∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re := by rw [accord]; field_simp
    rw [this]
    simp only [square, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [off, scatter, l, r]
  field_simp

variable [CompleteSpace V] {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {ω : ℝ} {Ψ : V}

omit [Fintype ι] in
theorem phases (r : ω ≠ 0) (θ : ℝ) : ω * (θ / ω) = θ := by field_simp

/-- Every moment is a state of length one, also those between the `K` moments. -/
theorem one (h : Timeless go a ω Ψ) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) (θ : ℝ) : ‖moment a Ψ K θ‖ = 1 := by
  obtain ⟨o, -, m, -⟩ := h.emerges hK hc
  obtain ⟨p, p1, hp⟩ := m (θ / ω)
  have z := o.1 ⟨0, Nat.pos_of_ne_zero hK⟩
  simp only [Nat.cast_zero, mul_zero, zero_div] at z
  have := congrArg norm (hp 0)
  rwa [(go _).norm_map, z, norm_smul, p1, one_mul, zero_add, phases h.runs, eq_comm] at this

/-- **At each moment the single clocks show the moment.** Let the clocks have the scatter `D` in a universe that never changes, and let `K` moments fit, `(K - 1) / N < 1 - D / 2`. Then in the moment `θ` the hands of the single clocks differ from the angle `θ` by a mean square of at most `2 - 2 s` on average over the clocks, where `s = (1 - 1 / K) √(1 - D / 2 - (K - 1) / N)`. The clocks need not be alike. -/
theorem shows [Nonempty ι] (h : Timeless go a ω Ψ) (full : ∀ i, ‖a i Ψ‖ = 1) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < 1 - scatter a Ψ / 2) (θ : ℝ) :
    (∑ i, ‖a i (moment a Ψ K θ) - turn θ • moment a Ψ K θ‖ ^ 2) / Fintype.card ι ≤ 2 - 2 * ((1 - 1 / K) * √(1 - scatter a Ψ / 2 - (K - 1) / Fintype.card ι)) := by
  rw [← agreement a Ψ full] at hc ⊢
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, hs, hp⟩ := (h.emerges hK hc).2.2.2
  set Φ := moment a Ψ K θ with hΦ
  have n : ‖Φ‖ = 1 := one h hK hc θ
  have e : ∀ i, ‖a i Φ - turn θ • Φ‖ ^ 2 ≤ 2 - 2 * (conj (turn θ) * ⟪Φ, a i Φ⟫_ℂ).re := fun i => by
    have l : ‖a i Φ‖ ≤ 1 := by simpa [n] using (a i).le_of_opNorm_le (h.small i) Φ
    have : (⟪a i Φ, turn θ • Φ⟫_ℂ).re = (conj (turn θ) * ⟪Φ, a i Φ⟫_ℂ).re := by
      rw [inner_smul_right, ← Complex.conj_re, map_mul, inner_conj_symm]
    rw [square, this, norm_smul, turn_norm, n]
    nlinarith [norm_nonneg (a i Φ)]
  have t : ∑ i, (conj (turn θ) * ⟪Φ, a i Φ⟫_ℂ).re = Fintype.card ι * s := by
    have q := hp θ
    rw [← hΦ, mean_apply, inner_smul_right, inner_sum] at q
    have c : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    rw [← Complex.re_sum, ← Finset.mul_sum, show ∑ i, ⟪Φ, a i Φ⟫_ℂ = Fintype.card ι * (s * turn θ) by rw [← q, mul_inv_cancel_left₀ c]]
    have u : conj (turn θ) * turn θ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
    rw [show conj (turn θ) * ((Fintype.card ι : ℂ) * (s * turn θ)) = (Fintype.card ι * s : ℝ) * (conj (turn θ) * turn θ) by push_cast; ring, u, mul_one, Complex.ofReal_re]
  rw [div_le_iff₀ p]
  calc _ ≤ ∑ i, (2 - 2 * (conj (turn θ) * ⟪Φ, a i Φ⟫_ℂ).re) := Finset.sum_le_sum fun i _ => e i
    _ = 2 * Fintype.card ι - 2 * (Fintype.card ι * s) := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, t]; simp [mul_comm]
    _ ≤ _ := by nlinarith

/-- **Nearly every single clock does.** Of `N` clocks, at most the share `(2 - 2 s) / r` has a hand whose mean square distance from the angle of the moment is `r` or more. -/
theorem nearly [Nonempty ι] (h : Timeless go a ω Ψ) (full : ∀ i, ‖a i Ψ‖ = 1) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < 1 - scatter a Ψ / 2) (θ : ℝ) {r : ℝ} (hr : 0 < r) (A : Finset ι) (hA : ∀ i ∈ A, r ≤ ‖a i (moment a Ψ K θ) - turn θ • moment a Ψ K θ‖ ^ 2) :
    (A.card : ℝ) / Fintype.card ι ≤ (2 - 2 * ((1 - 1 / K) * √(1 - scatter a Ψ / 2 - (K - 1) / Fintype.card ι))) / r := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have l : A.card * r ≤ ∑ i, ‖a i (moment a Ψ K θ) - turn θ • moment a Ψ K θ‖ ^ 2 := by
    calc _ = ∑ i ∈ A, r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (Finset.sum_le_sum hA).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _)
  rw [le_div_iff₀ hr]
  calc _ = A.card * r / Fintype.card ι := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := shows h full hK hc θ

#print axioms scatter_nonneg
#print axioms square
#print axioms agreement
#print axioms half
#print axioms phases
#print axioms one
#print axioms shows
#print axioms nearly
end Scatter
