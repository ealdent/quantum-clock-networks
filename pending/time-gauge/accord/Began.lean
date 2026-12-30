import OneTime

/- **Where the order of the clocks can come from.** Most states with a fixed energy have no time. So why should a universe without change have one? Here is one answer. Take a state `Φ` in which the clocks have been set together, as after a common beginning. It is a sum of parts `P e` with fixed energies. Each part is a universe without change. The agreement of the clocks in `Φ` is the average of the agreements in the parts. So what remains of a common beginning after all times are put together still has a time. -/
namespace Began
open scoped InnerProductSpace ComplexConjugate
open Accord OneTime

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem turn_conj (θ : ℝ) : conj (turn θ) = turn (-θ) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp

theorem turn_back (θ : ℝ) : conj (turn θ) * turn θ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]
  simp

/-- States with different energies are orthogonal. -/
theorem energies {go : ℝ → V →ₗᵢ[ℂ] V} {x y : V} {e f : ℝ} (hx : ∀ t, go t x = turn (e * t) • x) (hy : ∀ t, go t y = turn (f * t) • y) (h : e ≠ f) : ⟪x, y⟫_ℂ = 0 := by
  have d : f - e ≠ 0 := sub_ne_zero.mpr h.symm
  have i := (go (Real.pi / (f - e))).inner_map_map x y
  have m : conj (turn (e * (Real.pi / (f - e)))) * turn (f * (Real.pi / (f - e))) = -1 := by
    rw [turn_conj, ← turn_add, show f * (Real.pi / (f - e)) + -(e * (Real.pi / (f - e))) = Real.pi by field_simp; ring, turn, Complex.exp_pi_mul_I]
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc, m] at i
  have : (2 : ℂ) * ⟪x, y⟫_ℂ = 0 := by linear_combination -i
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- The parts of a state with fixed energies. Different parts have different energies. -/
structure Parts (go : ℝ → V →ₗᵢ[ℂ] V) (E : κ → ℝ) (P : κ → V) (Φ : V) : Prop where
  sum : Φ = ∑ e, P e
  fixed : ∀ e t, go t (P e) = turn (E e * t) • P e
  differ : Function.Injective E

variable {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {ω : ℝ} {E : κ → ℝ} {P : κ → V} {Φ : V}

theorem Parts.square (h : Parts go E P Φ) : ‖Φ‖ ^ 2 = ∑ e, ‖P e‖ ^ 2 := by
  classical
  have k : ∀ x : V, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have : (((‖Φ‖ ^ 2 : ℝ)) : ℂ) = ((∑ e, ‖P e‖ ^ 2 : ℝ) : ℂ) := by
    rw [k, Complex.ofReal_sum]
    conv_lhs => rw [h.sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inner_sum, Finset.sum_eq_single e, k]
    · exact fun f _ hf => energies (h.fixed e) (h.fixed f) (h.differ.ne hf.symm)
    · simp
  exact_mod_cast this

/-- The hand takes the parts of a state to the parts of what it makes of the state. -/
theorem Parts.hand (h : Parts go E P Φ) {M : V →L[ℂ] V} (hM : ∀ t v, M (go t v) = turn (ω * t) • go t (M v)) : Parts go (fun e => E e - ω) (fun e => M (P e)) (M Φ) where
  sum := by rw [h.sum, map_sum]
  fixed e t := by
    have := hM t (P e)
    rw [h.fixed, map_smul] at this
    calc go t (M (P e)) = (conj (turn (ω * t)) * turn (ω * t)) • go t (M (P e)) := by rw [turn_back, one_smul]
      _ = conj (turn (ω * t)) • turn (E e * t) • M (P e) := by rw [mul_smul, ← this]
      _ = _ := by rw [smul_smul, turn_conj, mul_comm, show (E e - ω) * t = -(ω * t) + E e * t by ring, turn_add]
  differ e f hef := h.differ (by simpa using hef)

/-- **The agreement is shared out among the energies.** Nothing of it is lost if only the parts with fixed energies are kept. -/
theorem Parts.accord (h : Parts go E P Φ) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) : Accord.accord a Φ = ∑ e, Accord.accord a (P e) := by
  have hM : ∀ t v, mean a (go t v) = turn (ω * t) • go t (mean a v) := fun t v => by
    simp only [mean_apply, ticks, map_smul, map_sum, ← Finset.smul_sum]
    rw [smul_comm]
  rw [← mean_sq, (h.hand hM).square]
  exact Finset.sum_congr rfl fun e _ => mean_sq a (P e)

/-- The part with the energy `E e`, with length one. -/
noncomputable def whole (P : κ → V) (e : κ) : V := ((‖P e‖⁻¹ : ℝ) : ℂ) • P e

theorem accord_smul (a : ι → V →L[ℂ] V) (r : ℝ) (v : V) : Accord.accord a ((r : ℂ) • v) = r ^ 2 * Accord.accord a v := by
  rw [← mean_sq, ← mean_sq, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The agreement of a state is the average of the agreements in the universes without change that it contains. -/
theorem Parts.average (h : Parts go E P Φ) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) : Accord.accord a Φ = ∑ e, ‖P e‖ ^ 2 * Accord.accord a (whole P e) := by
  rw [h.accord ticks]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [whole, accord_smul, ← mul_assoc]
  by_cases p : P e = 0
  · simp [p, ← mean_sq]
  · have : ‖P e‖ ≠ 0 := norm_ne_zero_iff.mpr p
    rw [← mul_pow, mul_inv_cancel₀ this, one_pow, one_mul]

variable [CompleteSpace V]

omit [Fintype ι] in
theorem Parts.timeless (h : Parts go E P Φ) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) (runs : ω ≠ 0) {e : κ} (he : P e ≠ 0) :
    Timeless go a ω (whole P e) where
  one := by rw [whole, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  rest t := ⟨turn (E e * t), by rw [whole, map_smul, h.fixed, smul_comm]⟩
  small := small
  separate := separate
  ticks := ticks
  runs := runs

/-- **A common beginning leaves a time.** Suppose that the pairs of clocks agree with `c` in some state. Then this state contains a universe without change in which they agree with at least `c`. -/
theorem Parts.inherits (h : Parts go E P Φ) (one : ‖Φ‖ = 1) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) (runs : ω ≠ 0) :
    ∃ e, Timeless go a ω (whole P e) ∧ Accord.accord a Φ ≤ Accord.accord a (whole P e) := by
  by_contra no
  push_neg at no
  have s := h.square
  rw [one, one_pow] at s
  obtain ⟨e, he⟩ : ∃ e, P e ≠ 0 := by
    by_contra all
    push_neg at all
    simp [all] at s
  have lt : ∑ e, ‖P e‖ ^ 2 * Accord.accord a (whole P e) < ∑ e, ‖P e‖ ^ 2 * Accord.accord a Φ := by
    refine Finset.sum_lt_sum (fun f _ => ?_) ⟨e, Finset.mem_univ e, ?_⟩
    · by_cases p : P f = 0
      · simp [p]
      · exact mul_le_mul_of_nonneg_left (no f (h.timeless small separate ticks runs p)).le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_left (no e (h.timeless small separate ticks runs he)) (pow_pos (norm_pos_iff.mpr he) 2)
  rw [← h.average ticks, ← Finset.sum_mul, ← s, one_mul] at lt
  exact lt_irrefl _ lt

/-- **And this is not an exception.** With a chance of at least `c / 2`, the energy is one for which the clocks agree with at least `c / 2`. -/
theorem Parts.often (h : Parts go E P Φ) (one : ‖Φ‖ = 1) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) (runs : ω ≠ 0)
    [DecidablePred fun e => Accord.accord a Φ / 2 ≤ Accord.accord a (whole P e)] :
    Accord.accord a Φ / 2 ≤ ∑ e ∈ Finset.univ.filter (fun e => Accord.accord a Φ / 2 ≤ Accord.accord a (whole P e)), ‖P e‖ ^ 2 := by
  have c0 := accord_nonneg a Φ
  have s := h.square
  rw [one, one_pow] at s
  have p : ∀ e, ‖P e‖ ^ 2 * Accord.accord a (whole P e) ≤ (if Accord.accord a Φ / 2 ≤ Accord.accord a (whole P e) then ‖P e‖ ^ 2 else 0) + ‖P e‖ ^ 2 * (Accord.accord a Φ / 2) := fun e => by
    have q := sq_nonneg ‖P e‖
    split_ifs with l
    · by_cases z : P e = 0
      · simp [z]
      · have := accord_le a small (h.timeless small separate ticks runs z).one
        nlinarith
    · push_neg at l
      nlinarith
  have t := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => p e
  rw [← h.average ticks, Finset.sum_add_distrib, ← Finset.sum_mul, ← s, one_mul, ← Finset.sum_filter] at t
  linarith

omit [CompleteSpace V] in
/-- Clocks that are set in the same way, each by itself: every hand has the average `α`. Then they agree with almost `|α|²`. -/
theorem set (a : ι → V →L[ℂ] V) {Φ : V} {α : ℂ} (h : ∀ i j, i ≠ j → ⟪a i Φ, a j Φ⟫_ℂ = ((‖α‖ ^ 2 : ℝ) : ℂ)) (hι : 0 < Fintype.card ι) : (1 - 1 / Fintype.card ι) * ‖α‖ ^ 2 ≤ Accord.accord a Φ := by
  classical
  have n : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have r : ∀ i, (Fintype.card ι - 1 : ℝ) * ‖α‖ ^ 2 ≤ ∑ j, (⟪a i Φ, a j Φ⟫_ℂ).re := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have d : 0 ≤ (⟪a i Φ, a i Φ⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
    have o : ∑ j ∈ Finset.univ.erase i, (⟪a i Φ, a j Φ⟫_ℂ).re = (Fintype.card ι - 1 : ℝ) * ‖α‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => by rw [h i j (Finset.ne_of_mem_erase hj).symm, Complex.ofReal_re], Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub hι, Nat.cast_one]
    linarith
  have t := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => r i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  rw [Accord.accord, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) t
  field_simp

/-- **A beginning with clocks that are set alike.** There is a universe without change in it that has `K` moments, as soon as there are enough clocks. -/
theorem Parts.time (h : Parts go E P Φ) (one : ‖Φ‖ = 1) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) (runs : ω ≠ 0) (hι : 0 < Fintype.card ι)
    {α : ℂ} (alike : ∀ i j, i ≠ j → ⟪a i Φ, a j Φ⟫_ℂ = ((‖α‖ ^ 2 : ℝ) : ℂ)) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < (1 - 1 / Fintype.card ι) * ‖α‖ ^ 2) :
    ∃ e, (∀ t, ∃ p : ℂ, go t (whole P e) = p • whole P e) ∧ Orthonormal ℂ (fun k : Fin K => moment a (whole P e) K (2 * Real.pi * (k : ℕ) / K)) ∧
      whole P e = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment a (whole P e) K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (moment a (whole P e) K θ) = p • moment a (whole P e) K (θ + ω * t)) := by
  obtain ⟨e, he, ge⟩ := h.inherits one small separate ticks runs
  obtain ⟨h1, h2, h3, -⟩ := he.emerges hK (hc.trans_le ((set a alike hι).trans ge))
  exact ⟨e, he.rest, h1, h2, h3⟩

#print axioms turn_conj
#print axioms turn_back
#print axioms energies
#print axioms Parts.square
#print axioms Parts.hand
#print axioms Parts.accord
#print axioms accord_smul
#print axioms Parts.average
#print axioms Parts.timeless
#print axioms Parts.inherits
#print axioms Parts.often
#print axioms set
#print axioms Parts.time
end Began
