import Unasked
import Whether
import Dicke

/- **A time without anybody naming the clocks.** The universe has parts, and each part has a list of operators that the movement turns at the rate `ω`. Nobody says which of them is a hand or where its zero point is. The matrix of all pairs of these operators in the state decides whether there is a time, and it supplies the hands. Operators that turn at different rates never agree, and neither do two crowds if a movement that leaves the state alone turns only one of them. -/
namespace Found
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Unasked ContinuousLinearMap Filter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Two operators that a movement turns differently do not agree.** The movement `U` leaves the state alone and turns `A` by `u` and `B` by another number. Then `A` and `B` do not agree at all in this state. -/
theorem unlike {U : V →ₗᵢ[ℂ] V} {Ψ : V} (hΨ : ‖Ψ‖ = 1) {p : ℂ} (hp : U Ψ = p • Ψ) {u u' : ℂ} (hu : ‖u‖ = 1) (huu : u ≠ u') {A B : V →L[ℂ] V}
    (hA : ∀ v, A (U v) = u • U (A v)) (hB : ∀ v, B (U v) = u' • U (B v)) : ⟪A Ψ, B Ψ⟫_ℂ = 0 := by
  have pn : ‖p‖ = 1 := by
    have := U.norm_map Ψ
    rwa [hp, norm_smul, hΨ, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  have uu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have e : ⟪p • A Ψ, p • B Ψ⟫_ℂ = ⟪u • U (A Ψ), u' • U (B Ψ)⟫_ℂ := by rw [← hA, ← hB, hp, map_smul, map_smul]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, U.inner_map_map] at e
  have k : (1 - conj u * u') * ⟪A Ψ, B Ψ⟫_ℂ = 0 := by linear_combination e - pp * ⟪A Ψ, B Ψ⟫_ℂ
  refine (mul_eq_zero.mp k).resolve_left fun z => huu ?_
  have : conj u * u' = 1 := (sub_eq_zero.mp z).symm
  calc u = u * (conj u * u') := by rw [this, mul_one]
    _ = (conj u * u) * u' := by ring
    _ = u' := by rw [uu, one_mul]

/-- **Hands at different rates do not agree.** In a universe without change, an operator that turns at the rate `ω` and one that turns at another rate do not agree at all. So every rate has its own crowd. -/
theorem rates {go : ℝ → V →ₗᵢ[ℂ] V} {Ψ : V} (hΨ : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {ω ω' : ℝ} (h : ω ≠ ω') {A B : V →L[ℂ] V}
    (hA : ∀ t v, A (go t v) = turn (ω * t) • go t (A v)) (hB : ∀ t v, B (go t v) = turn (ω' * t) • go t (B v)) : ⟪A Ψ, B Ψ⟫_ℂ = 0 := by
  have d : ω - ω' ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨p, hp⟩ := rest (Real.pi / (ω - ω'))
  refine unlike hΨ hp (turn_norm _) ?_ (hA _) (hB _)
  have e : ω * (Real.pi / (ω - ω')) = ω' * (Real.pi / (ω - ω')) + Real.pi := by field_simp; ring
  have t1 : turn Real.pi = -1 := by rw [turn, Complex.exp_pi_mul_I]
  rw [e, turn_add, t1]
  intro q
  have n : turn (ω' * (Real.pi / (ω - ω'))) ≠ 0 := fun z => by
    have := turn_norm (ω' * (Real.pi / (ω - ω')))
    rw [z, norm_zero] at this
    exact zero_ne_one this
  have : (2 : ℂ) * turn (ω' * (Real.pi / (ω - ω'))) = 0 := by linear_combination -q
  exact n ((mul_eq_zero.mp this).resolve_left two_ne_zero)

section crowds
variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

theorem accord_mul (a : ι → V →L[ℂ] V) (Ψ : V) : (Fintype.card ι : ℝ) ^ 2 * accord a Ψ = ‖∑ i, a i Ψ‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with e | e
  · simp
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [accord_eq]
  field_simp

/-- **Two crowds whose hands never agree across have no common zero point.** If no hand of the first crowd agrees with a hand of the second, then turning all hands of the second crowd by one number `s` changes nothing in the agreement of all pairs. Each crowd adds its own agreement, and the relative zero point of the two is not in the state. -/
theorem offset (a : ι → V →L[ℂ] V) (b : κ → V →L[ℂ] V) (Ψ : V) (cross : ∀ i j, ⟪a i Ψ, b j Ψ⟫_ℂ = 0) (s : ℂ) (hs : ‖s‖ = 1) :
    (Fintype.card (ι ⊕ κ) : ℝ) ^ 2 * accord (Sum.elim a fun j => s • b j) Ψ = (Fintype.card ι : ℝ) ^ 2 * accord a Ψ + (Fintype.card κ : ℝ) ^ 2 * accord b Ψ := by
  rw [accord_mul, accord_mul, accord_mul, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.smul_apply, ← Finset.smul_sum]
  have z : ⟪∑ i, a i Ψ, s • ∑ j, b j Ψ⟫_ℂ = 0 := by
    rw [inner_smul_right, sum_inner]
    simp [inner_sum, cross]
  rw [@norm_add_sq ℂ, z, norm_smul, hs, one_mul]
  simp

/-- **Parts that are not linked have no time, whatever is taken as the hands.** Let the universe be unchanging. Take any operators of size at most one that turn at a rate other than zero, one for each part. If the pairs of different parts are independent of each other up to `κ`, then the pairs agree with at most `1 / N + κ`. For a state that is a product over the parts, `κ` is zero for all operators of the parts. -/
theorem unlinked {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {ω : ℝ} {Ψ : V} (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) (small : ∀ i, ‖a i‖ ≤ 1)
    (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) {κ : ℝ} (hκ : 0 ≤ κ) (weak : ∀ i j, i ≠ j → ‖⟪a i Ψ, a j Ψ⟫_ℂ - ⟪a i Ψ, Ψ⟫_ℂ * ⟪Ψ, a j Ψ⟫_ℂ‖ ≤ κ) :
    accord a Ψ ≤ 1 / Fintype.card ι + κ := by
  classical
  rcases isEmpty_or_nonempty ι with e | e
  · simp [accord, hκ]
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have alone : ∀ j, ⟪Ψ, a j Ψ⟫_ℂ = 0 := fun j => by
    simpa using turning one rest runs (M := a j) (fun t v => ticks t j v) 0 1 (by norm_num)
  have each : ∀ i j, (⟪a i Ψ, a j Ψ⟫_ℂ).re ≤ (if i = j then 1 else 0) + κ := fun i j => by
    split_ifs with h
    · subst h
      have e : (⟪a i Ψ, a i Ψ⟫_ℂ).re = ‖a i Ψ‖ ^ 2 := @inner_self_eq_norm_sq ℂ V _ _ _ _
      have := (a i).le_of_opNorm_le (small i) Ψ
      rw [one, mul_one] at this
      rw [e]
      nlinarith [pow_le_one₀ (norm_nonneg _) this (n := 2)]
    · have := weak i j h
      rw [alone j, mul_zero, sub_zero] at this
      linarith [Complex.re_le_norm ⟪a i Ψ, a j Ψ⟫_ℂ]
  have tot : ∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re ≤ Fintype.card ι * (1 + Fintype.card ι * κ) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each i j
    refine this.trans (le_of_eq ?_)
    simp [Finset.sum_add_distrib]
    ring
  rw [accord, div_le_iff₀ (by positivity)]
  refine tot.trans (le_of_eq ?_)
  field_simp
end crowds

section emerge
variable [CompleteSpace V] {ι : Type*} [Fintype ι] {α : Type*} [Fintype α]

/-- The parts with their lists of operators that turn at the rate `ω`, in a universe without change. No hand is named. -/
structure Parts (go : ℝ → V →ₗᵢ[ℂ] V) (b : ι → α → V →L[ℂ] V) (ω : ℝ) (Ψ : V) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ
  runs : ω ≠ 0
  ticks : ∀ t i k v, b i k (go t v) = turn (ω * t) • go t (b i k v)
  apart : ∀ i j, i ≠ j → ∀ k l, b i k * adjoint (b j l) = adjoint (b j l) * b i k
  synth : ∀ i (z : α → ℂ), ‖∑ k, z k • b i k‖ ≤ √(∑ k, ‖z k‖ ^ 2)

variable {go : ℝ → V →ₗᵢ[ℂ] V} {b : ι → α → V →L[ℂ] V} {ω : ℝ} {Ψ : V}

omit [Fintype ι] in
/-- Whatever is chosen from the lists with size at most one is a crowd of clocks in the earlier sense. -/
theorem Parts.timeless (h : Parts go b ω Ψ) {z : ι → α → ℂ} (hz : ∀ i, ‖mix b z i‖ ≤ 1) : Timeless go (mix b z) ω Ψ where
  one := h.one
  rest := h.rest
  small := hz
  runs := h.runs
  ticks := fun t i v => by
    simp only [mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, h.ticks, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  separate := fun i j hij => by
    simp only [mix, map_sum, map_smulₛₗ, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h.apart i j hij]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-- **A time from the matrix of all pairs, with no clock named.** Nothing changes in the universe as a whole. Each of its `N` parts has a list of operators that turn at the rate `ω`. Let the matrix of all pairs of these operators have on some coefficients `y` at least the value `ε N` times the squared length of `y`, and let `ε²` be more than `(K - 1) / N`. Then every part has an operator in the span of its list, its hand, such that with these hands the state is exactly an equal sum of `K` moments that can be told apart perfectly. The movement takes every moment to the next, and in the moment `θ` the average hand points at `θ`. The hands and their zero points are not put in. -/
theorem Parts.emerges (h : Parts go b ω Ψ) (y : ι → α → ℂ) (hy : 0 < ∑ i, ∑ k, ‖y i k‖ ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (big : ε * Fintype.card ι * ∑ i, ∑ k, ‖y i k‖ ^ 2 ≤ ‖∑ i, mix b y i Ψ‖ ^ 2) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < ε ^ 2) :
    ∃ z : ι → α → ℂ, (∀ i, ‖mix b z i‖ ≤ 1) ∧ ε ^ 2 ≤ accord (mix b z) Ψ ∧
      Orthonormal ℂ (fun k : Fin K => moment (mix b z) Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (mix b z) Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (moment (mix b z) Ψ K θ) = p • moment (mix b z) Ψ K (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(ε ^ 2 - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment (mix b z) Ψ K θ, mean (mix b z) (moment (mix b z) Ψ K θ)⟫_ℂ = s * turn θ := by
  obtain ⟨z, hz, hacc⟩ := matrix b h.synth h.one y hy hε big
  obtain ⟨e1, e2, e3, s, e4, e5⟩ := (h.timeless hz).emerges hK (hc.trans_le hacc)
  refine ⟨z, hz, hacc, e1, e2, e3, s, le_trans ?_ e4, e5⟩
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have : (0 : ℝ) ≤ 1 - 1 / K := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact k1
  gcongr

/-- **The crowd of the opposite hands.** The opposite hands turn at the opposite rate. Their pairs agree almost as well as the pairs of the hands: the difference is at most `1 / N`. -/
theorem mirror (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Separate a) {Ψ : V} (hΨ : ‖Ψ‖ = 1) : accord a Ψ - 1 / Fintype.card ι ≤ accord (fun i => adjoint (a i)) Ψ := by
  have hs' : Separate (fun i => adjoint (a i)) := fun i j hij => by
    simp only [adjoint_adjoint]
    exact (hs j i hij.symm).symm
  have ha' : ∀ i, ‖adjoint (a i)‖ ≤ 1 := fun i => by rw [LinearIsometryEquiv.norm_map]; exact ha i
  have e : adjoint (mean fun i => adjoint (a i)) = mean a := by
    simp [mean, map_sum, map_smulₛₗ]
  have := mean_calm _ ha' hs' Ψ
  rw [e, mean_sq, mean_sq, hΨ] at this
  rw [one_div]
  linarith
end emerge

section whether
variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {α : ℕ → Type*} [∀ n, Fintype (α n)]

/-- **The criterion with no clock named.** Take universes with more and more parts, each part with a list of operators. Suppose that in the span of a list the size of an operator is at most the length of its coefficients, and that a size of at most one allows a squared length of at most `d`. Then hands can be chosen from the lists so that their pairs keep a fixed amount of agreement if and only if the largest value of the matrix of all pairs, on coefficients of length one, stays above a fixed share of the number of parts. -/
theorem criterion (b : ∀ n, ι n → α n → V n →L[ℂ] V n) (Ψ : ∀ n, V n) (one : ∀ n, ‖Ψ n‖ = 1) (synth : ∀ n i (z : α n → ℂ), ‖∑ k, z k • b n i k‖ ≤ √(∑ k, ‖z k‖ ^ 2))
    {d : ℝ} (hd : 0 < d) (anal : ∀ n i (z : α n → ℂ), ‖∑ k, z k • b n i k‖ ≤ 1 → ∑ k, ‖z k‖ ^ 2 ≤ d) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ z : ι n → α n → ℂ, (∀ i, ‖mix (b n) z i‖ ≤ 1) ∧ c ≤ accord (mix (b n) z) (Ψ n)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ y : ι n → α n → ℂ, 0 < ∑ i, ∑ k, ‖y i k‖ ^ 2 ∧ ε * Fintype.card (ι n) * ∑ i, ∑ k, ‖y i k‖ ^ 2 ≤ ‖∑ i, mix (b n) y i (Ψ n)‖ ^ 2 := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c / d, by positivity, h.mono ?_⟩
    rintro n ⟨z, hz, hacc⟩
    have m := matrix_needed (b n) (anal n) (Ψ n) z hz
    have t0 : 0 ≤ ∑ i, ∑ k, ‖z i k‖ ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
    have pos : 0 < ∑ i, ∑ k, ‖z i k‖ ^ 2 := by
      rcases eq_or_lt_of_le t0 with e | e
      · exfalso
        have zz : ∀ i k, z i k = 0 := fun i k => by
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity).mp e.symm i (Finset.mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp h1 k (Finset.mem_univ k)
          simpa using h2
        have : accord (mix (b n) z) (Ψ n) = 0 := by simp [accord, mix, zz]
        linarith
      · exact e
    refine ⟨z, pos, ?_⟩
    have n0 : (0 : ℝ) ≤ Fintype.card (ι n) := Nat.cast_nonneg _
    have : c * Fintype.card (ι n) * ∑ i, ∑ k, ‖z i k‖ ^ 2 ≤ d * ‖∑ i, mix (b n) z i (Ψ n)‖ ^ 2 := le_trans (by gcongr) m
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd]
    linarith
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε ^ 2, by positivity, h.mono ?_⟩
    rintro n ⟨y, hy, big⟩
    exact matrix (b n) (synth n) (one n) y hy hε.le big
end whether

#print axioms unlike
#print axioms rates
#print axioms accord_mul
#print axioms offset
#print axioms unlinked
#print axioms Parts.timeless
#print axioms Parts.emerges
#print axioms mirror
#print axioms criterion
end Found
