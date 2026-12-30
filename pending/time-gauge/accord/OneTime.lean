import Accord
import Instants

/- **A crowd of clocks in a universe without change.** The whole has a definite total energy, so the movement `go t` that the energy causes does nothing to its state. There are `N` clocks. The movement turns each hand at the rate `ω`. The clocks may act on each other and on everything else in any way that leaves this true. The question is when there is a time. -/
namespace OneTime
open scoped InnerProductSpace ComplexConjugate
open Accord Instants

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι]

/-- The number `exp(iθ)` for a hand at the angle `θ`. -/
noncomputable def turn (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

omit [CompleteSpace V] in
theorem turn_norm (θ : ℝ) : ‖turn θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

omit [CompleteSpace V] in
theorem turn_add (θ φ : ℝ) : turn (θ + φ) = turn φ * turn θ := by
  rw [turn, turn, turn, ← Complex.exp_add]
  push_cast
  ring_nf

theorem mark_turn (K k : ℕ) : mark K ^ k = turn (2 * Real.pi * k / K) := by
  rw [mark, turn, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- A universe without change that contains clocks. -/
structure Timeless (go : ℝ → V →ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (ω : ℝ) (Ψ : V) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ
  small : ∀ i, ‖a i‖ ≤ 1
  separate : Separate a
  ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)
  runs : ω ≠ 0

variable {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {ω : ℝ} {Ψ : V}

theorem Timeless.mean_ticks (h : Timeless go a ω Ψ) (t : ℝ) (v : V) : mean a (go t v) = turn (ω * t) • go t (mean a v) := by
  simp only [mean_apply, h.ticks, map_smul, map_sum, ← Finset.smul_sum]
  rw [smul_comm]

omit [Fintype ι] in
theorem Timeless.phase (h : Timeless go a ω Ψ) (t : ℝ) : ∃ p : ℂ, ‖p‖ = 1 ∧ go t Ψ = p • Ψ := by
  obtain ⟨p, hp⟩ := h.rest t
  refine ⟨p, ?_, hp⟩
  have := (go t).norm_map Ψ
  rwa [hp, norm_smul, h.one, mul_one] at this

omit [CompleteSpace V] in
/-- An operator whose hand turns under the movement, applied several times, gives orthogonal states. -/
theorem turning (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) {M : V →L[ℂ] V} (hM : ∀ t v, M (go t v) = turn (ω * t) • go t (M v)) : Turns M Ψ := fun l k hlk => by
  have d : (l : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlk)
  set t : ℝ := Real.pi / (ω * (l - k)) with ht
  obtain ⟨p, hp⟩ := rest t
  have pn : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [hp, norm_smul, one, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  have uu : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have h' : ∀ v, go t (M v) = conj (turn (ω * t)) • M (go t v) := fun v => by rw [hM, smul_smul, uu, one_smul]
  have e : ∀ n : ℕ, go t ((M ^ n) Ψ) = (p * conj (turn (ω * t)) ^ n) • (M ^ n) Ψ := fun n => by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have s : (M ^ (n + 1)) Ψ = M ((M ^ n) Ψ) := by rw [pow_succ']; rfl
      rw [s, h', ih, map_smul, smul_smul]
      congr 1
      ring
  have i := (go t).inner_map_map ((M ^ l) Ψ) ((M ^ k) Ψ)
  have c : ∀ n : ℕ, turn (ω * t) ^ n = turn (n * (ω * t)) := fun n => by
    rw [turn, turn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have m : turn (l * (ω * t)) * conj (turn (k * (ω * t))) = -1 := by
    have : conj (turn (k * (ω * t))) = turn (-(k * (ω * t))) := by
      rw [turn, turn, ← Complex.exp_conj]
      simp
    rw [this, mul_comm, ← turn_add, show l * (ω * t) + -(k * (ω * t)) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
  rw [e, e, inner_smul_left, inner_smul_right, map_mul, map_pow, Complex.conj_conj, ← map_pow, c, c] at i
  have j : (turn (l * (ω * t)) * conj (turn (k * (ω * t)))) * ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ = ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ := by
    calc _ = (conj p * p) * (turn (l * (ω * t)) * conj (turn (k * (ω * t)))) * ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ := by rw [pp, one_mul]
      _ = conj p * turn (l * (ω * t)) * (p * conj (turn (k * (ω * t))) * ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ) := by ring
      _ = _ := i
  rw [m] at j
  have : (2 : ℂ) * ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ = 0 := by linear_combination -j
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem Timeless.turns (h : Timeless go a ω Ψ) : Turns (mean a) Ψ := turning h.one h.rest h.runs h.mean_ticks

omit [Fintype ι] in
/-- **A clock alone shows nothing.** On average its hand points nowhere. -/
theorem Timeless.alone (h : Timeless go a ω Ψ) (i : ι) : ⟪Ψ, a i Ψ⟫_ℂ = 0 := by
  simpa using turning h.one h.rest h.runs (M := a i) (fun t v => h.ticks t i v) 0 1 (by norm_num)

/-- The state of the whole at the moment at which the clocks show the angle `θ`. -/
noncomputable def moment (a : ι → V →L[ℂ] V) (Ψ : V) (K : ℕ) (θ : ℝ) : V := instant (mean a) Ψ K (turn θ)

/-- **Time from pairs of clocks.** Nothing changes in the universe as a whole. Let `N` be the number of clocks and `c` the average agreement of its pairs. If `c` is more than `(K - 1) / N`, then the state of the universe is exactly an equal sum of `K` moments.

* The moments can be told apart perfectly.
* In the moment `θ` the clocks point at `θ`, with a length of at least about `√c`.
* The total energy takes every moment to the next. So everything in the universe changes from moment to moment by Schrödinger's equation. -/
theorem Timeless.emerges (h : Timeless go a ω Ψ) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) :
    Orthonormal ℂ (fun k : Fin K => moment a Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment a Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (moment a Ψ K θ) = p • moment a Ψ K (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(accord a Ψ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment a Ψ K θ, mean a (moment a Ψ K θ)⟫_ℂ = s * turn θ := by
  have m := moments h.one h.turns (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) (mean_calm a h.small h.separate) hK (by rwa [mean_sq, ← div_eq_mul_inv])
  rw [mean_sq, ← div_eq_mul_inv] at m
  simp only [mark_turn] at m
  refine ⟨m.1, m.2.1, fun t => ?_, _, m.2.2.2, fun θ => m.2.2.1 _ (turn_norm θ)⟩
  obtain ⟨p, p1, hp⟩ := h.phase t
  refine ⟨p, p1, fun θ => ?_⟩
  have := follows (U := (go t).toContinuousLinearMap) (turn_norm (ω * t)) (fun v => h.mean_ticks t v) hp K (turn θ)
  rw [moment, moment, turn_add]
  exact this

/-- **Everything else changes with this time by the law of the whole.** What `B` shows at the moment `θ + ω t` is what the movement `go t` makes of it from the moment `θ`. -/
theorem Timeless.law (h : Timeless go a ω Ψ) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) (B : V →L[ℂ] V) (θ t : ℝ) :
    ⟪moment a Ψ K (θ + ω * t), B (moment a Ψ K (θ + ω * t))⟫_ℂ = ⟪go t (moment a Ψ K θ), B (go t (moment a Ψ K θ))⟫_ℂ := by
  obtain ⟨p, p1, hp⟩ := (h.emerges hK hc).2.2.1 t
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p1]; simp
  rw [hp, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, pp, one_mul]

/-- **Every single clock shows the time** if the clocks are alike, that is if exchanging them does not change the state. -/
theorem Timeless.each (h : Timeless go a ω Ψ) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ)
    (alike : ∀ i j, ∃ (P : V →ₗᵢ[ℂ] V) (τ : Equiv.Perm ι), P Ψ = Ψ ∧ τ i = j ∧ ∀ k v, a (τ k) (P v) = P (a k v)) :
    ∃ s : ℝ, (1 - 1 / K) * √(accord a Ψ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ i θ, ⟪moment a Ψ K θ, a i (moment a Ψ K θ)⟫_ℂ = s * turn θ := by
  obtain ⟨s, hs, hp⟩ := (h.emerges hK hc).2.2.2
  refine ⟨s, hs, fun i θ => ?_⟩
  have same : ∀ j, ⟪moment a Ψ K θ, a i (moment a Ψ K θ)⟫_ℂ = ⟪moment a Ψ K θ, a j (moment a Ψ K θ)⟫_ℂ := fun j => by
    obtain ⟨P, τ, P1, P2, P3⟩ := alike i j
    have m : ∀ v, mean a (P v) = P (mean a v) := fun v => by
      rw [mean_apply, mean_apply, map_smul, map_sum]
      congr 1
      rw [← Equiv.sum_comp τ]
      exact Finset.sum_congr rfl fun k _ => P3 k v
    have mm : ∀ l : ℕ, P ((mean a ^ l) Ψ) = (mean a ^ l) Ψ := fun l => by
      induction l with
      | zero => exact P1
      | succ l ih =>
        have s : (mean a ^ (l + 1)) Ψ = mean a ((mean a ^ l) Ψ) := by rw [pow_succ']; rfl
        rw [s, ← m, ih]
    have f : P (moment a Ψ K θ) = moment a Ψ K θ := by
      simp only [moment, instant, rung, map_smul, map_sum, mm]
    calc _ = ⟪P (moment a Ψ K θ), P (a i (moment a Ψ K θ))⟫_ℂ := (P.inner_map_map _ _).symm
      _ = _ := by rw [← P3, P2, f]
  have n : (Fintype.card ι : ℂ) ≠ 0 := by
    haveI : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero (α := ι)
  have := hp θ
  rw [← shown_eq, shown, Finset.sum_congr rfl fun j _ => (same j).symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ n] at this
  exact this

omit [CompleteSpace V] in
/-- **Without agreement there is no time.** Suppose that the state is an equal sum of `K` moments in any other way, that something else than the hands records which moment it is, and that in every moment the hands point at the mark of the moment with length `s`. Then the pairs of clocks agree with at least `s²`. -/
theorem otherwise {K : ℕ} (hK : K ≠ 0) {Φ : Fin K → V} (hΦ : Orthonormal ℂ Φ) (sum : Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k, Φ k)
    (R : Fin K → V →L[ℂ] V) (self : ∀ k v w, ⟪R k v, w⟫_ℂ = ⟪v, R k w⟫_ℂ) (record : ∀ k j, R k (Φ j) = if k = j then Φ j else 0) (apart : ∀ k v, R k (mean a v) = mean a (R k v))
    {s : ℝ} (hs : 0 ≤ s) {z : Fin K → ℂ} (hz : ∀ k, ‖z k‖ = 1) (points : ∀ k, ⟪Φ k, mean a (Φ k)⟫_ℂ = s * z k) : s ^ 2 ≤ accord a Ψ := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have r : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast
    rfl
  have cross : ∀ j k, ⟪Φ j, mean a (Φ k)⟫_ℂ = if j = k then s * z k else 0 := fun j k => by
    split_ifs with e
    · rw [e, points]
    · have : Φ j = R j (Φ j) := by rw [record, if_pos rfl]
      rw [this, self, apart, record, if_neg e, map_zero, inner_zero_right]
  have zz : ∀ k, conj (z k) * z k = 1 := fun k => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  set x : V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ k, z k • Φ k with hx
  have x1 : ⟪x, x⟫_ℂ = 1 := by
    have : ∀ k, ⟪z k • Φ k, ∑ j, z j • Φ j⟫_ℂ = 1 := fun k => by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hΦ, if_pos rfl, mul_one, zz]
      · intro j _ hj
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hΦ, if_neg hj.symm, mul_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
    rw [hx, inner_smul_left, inner_smul_right, sum_inner, Finset.sum_congr rfl fun k _ => this k, ← mul_assoc, Complex.conj_ofReal, r]
    simp [k0]
  have x2 : ‖x‖ ≤ 1 := by
    have := @inner_self_eq_norm_sq ℂ V _ _ _ x
    rw [x1] at this
    have e : (1 : ℝ) = ‖x‖ ^ 2 := by simpa using this
    nlinarith [norm_nonneg x]
  refine needed a Ψ x2 hs (le_of_eq ?_)
  have v : shown a Ψ x = s := by
    have : ∀ k, ⟪z k • Φ k, mean a (∑ j, Φ j)⟫_ℂ = s := fun k => by
      rw [map_sum, inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, cross, if_pos rfl]
        calc _ = s * (conj (z k) * z k) := by ring
          _ = s := by rw [zz, mul_one]
      · intro j _ hj
        rw [inner_smul_left, cross, if_neg hj.symm, mul_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
    rw [shown_eq, sum, map_smul, hx, inner_smul_left, inner_smul_right, sum_inner, Finset.sum_congr rfl fun k _ => this k, ← mul_assoc, Complex.conj_ofReal, r]
    simp [k0]
  rw [v, Complex.norm_real, Real.norm_of_nonneg hs]

#print axioms turn_norm
#print axioms turn_add
#print axioms mark_turn
#print axioms Timeless.mean_ticks
#print axioms Timeless.phase
#print axioms turning
#print axioms Timeless.turns
#print axioms Timeless.alone
#print axioms Timeless.emerges
#print axioms Timeless.law
#print axioms Timeless.each
#print axioms otherwise
end OneTime

#print axioms OneTime.turning
#print axioms OneTime.Timeless.alone
#print axioms OneTime.Timeless.emerges
#print axioms OneTime.Timeless.law
#print axioms OneTime.Timeless.each
#print axioms OneTime.otherwise
