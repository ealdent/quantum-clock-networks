import OneTime

/- **Clocks of different kinds.** Every hand turns at a rate of its own under the movement of the whole, and nobody says what the rates are. The whole does not change and its state has length one. -/
namespace Assorted
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The movement `go` turns the hand `M` at the rate `w`. -/
def Rate (go : ℝ → V →ₗᵢ[ℂ] V) (M : V →L[ℂ] V) (w : ℝ) : Prop := ∀ t v, M (go t v) = turn (w * t) • go t (M v)

variable {go : ℝ → V →ₗᵢ[ℂ] V} {Ψ : V}

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_conj (θ : ℝ) : conj (turn θ) = turn (-θ) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp

theorem turn_mul_conj (θ : ℝ) : conj (turn θ) * turn θ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp

/-- Doing nothing is a hand that does not turn. -/
theorem Rate.one : Rate go 1 0 := fun t v => by simp [turn_zero]

/-- One hand after another turns at the sum of the rates. -/
theorem Rate.mul {M M' : V →L[ℂ] V} {w w' : ℝ} (h : Rate go M w) (h' : Rate go M' w') : Rate go (M * M') (w + w') := fun t v => by
  rw [ContinuousLinearMap.mul_apply, h' t v, map_smul, h t (M' v), smul_smul, ContinuousLinearMap.mul_apply, add_mul, turn_add, mul_comm]

/-- The same hand `n` times turns `n` times as fast. -/
theorem Rate.pow {M : V →L[ℂ] V} {w : ℝ} (h : Rate go M w) (n : ℕ) : Rate go (M ^ n) (n * w) := by
  induction n with
  | zero => simpa using Rate.one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul h
    rwa [show (n : ℝ) * w + w = ((n + 1 : ℕ) : ℝ) * w by push_cast; ring] at this

/-- Another zero point does not change the rate. -/
theorem Rate.smul {M : V →L[ℂ] V} {w : ℝ} (h : Rate go M w) (c : ℂ) : Rate go (c • M) w := fun t v => by
  rw [ContinuousLinearMap.smul_apply, h t v, ContinuousLinearMap.smul_apply, map_smul, smul_comm]

/-- Two hands of one rate add up to a hand of this rate. -/
theorem Rate.add {M M' : V →L[ℂ] V} {w : ℝ} (h : Rate go M w) (h' : Rate go M' w) : Rate go (M + M') w := fun t v => by
  rw [ContinuousLinearMap.add_apply, h t v, h' t v, ContinuousLinearMap.add_apply, map_add, smul_add]

theorem Rate.back {M : V →L[ℂ] V} {w : ℝ} (h : Rate go M w) (t : ℝ) (v : V) : go t (M v) = conj (turn (w * t)) • M (go t v) := by
  rw [h t v, smul_smul, turn_mul_conj, one_smul]

/-- **Hands of different rates never agree.** If nothing changes in the whole, then what one hand makes of the state is orthogonal to what a hand of any other rate makes of it. -/
theorem apart (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {M M' : V →L[ℂ] V} {w w' : ℝ} (h : Rate go M w) (h' : Rate go M' w') (ne : w ≠ w') : ⟪M Ψ, M' Ψ⟫_ℂ = 0 := by
  have d : w - w' ≠ 0 := sub_ne_zero.mpr ne
  set t : ℝ := Real.pi / (w - w') with ht
  obtain ⟨p, hp⟩ := rest t
  have pn : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [hp, norm_smul, one, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  have i := (go t).inner_map_map (M Ψ) (M' Ψ)
  rw [h.back, h'.back, hp, map_smul, map_smul, smul_smul, smul_smul, inner_smul_left, inner_smul_right, map_mul, Complex.conj_conj] at i
  have m : turn (w * t) * conj (turn (w' * t)) = -1 := by
    rw [turn_conj, mul_comm, ← turn_add, show w * t + -(w' * t) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
  have j : (turn (w * t) * conj (turn (w' * t))) * ⟪M Ψ, M' Ψ⟫_ℂ = ⟪M Ψ, M' Ψ⟫_ℂ := by
    calc _ = (conj p * p) * (turn (w * t) * conj (turn (w' * t))) * ⟪M Ψ, M' Ψ⟫_ℂ := by rw [pp, one_mul]
      _ = turn (w * t) * conj p * (conj (turn (w' * t)) * p * ⟪M Ψ, M' Ψ⟫_ℂ) := by ring
      _ = _ := i
  rw [m] at j
  have : (2 : ℂ) * ⟪M Ψ, M' Ψ⟫_ℂ = 0 := by linear_combination -j
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **The rates come out.** Take two clocks with hands `a` and `b` whose rates `α` and `β` nobody knows. If `m` steps of the one hand agree at all with `n` steps of the other, then `m α = n β`. So the ratio of the rates can be read from the state of the whole. -/
theorem comes_out (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {a b : V →L[ℂ] V} {α β : ℝ} (ha : Rate go a α) (hb : Rate go b β) {m n : ℕ}
    (agree : ⟪(a ^ m) Ψ, (b ^ n) Ψ⟫_ℂ ≠ 0) : m * α = n * β := by
  by_contra ne
  exact agree (apart one rest (ha.pow m) (hb.pow n) ne)

/-- **Rates without a common measure.** If no whole number of turns of the one hand takes as long as a whole number of turns of the other, then all the states that steps of the two hands make from the state of the whole are orthogonal to each other. In particular no number of steps of the one agrees with any number of steps of the other. -/
theorem no_measure (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {a b : V →L[ℂ] V} {α β : ℝ} (ha : Rate go a α) (hb : Rate go b β)
    (none : ∀ p q : ℤ, p * α = q * β → p = 0 ∧ q = 0) {m n m' n' : ℕ} (ne : (m, n) ≠ (m', n')) : ⟪(a ^ m * b ^ n) Ψ, (a ^ m' * b ^ n') Ψ⟫_ℂ = 0 := by
  refine apart one rest ((ha.pow m).mul (hb.pow n)) ((ha.pow m').mul (hb.pow n')) fun e => ne ?_
  have := none ((m : ℤ) - m') ((n' : ℤ) - n) (by push_cast; linarith)
  have h1 : (m : ℤ) = m' := by linarith [this.1]
  have h2 : (n : ℤ) = n' := by linarith [this.2]
  rw [Prod.mk.injEq]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Clocks that all have different rates have no common time in their readings.** The average agreement of the pairs is at most `1 / N`, which is what every clock contributes by agreeing with itself. So `OneTime.Timeless.emerges` never applies to them, for any number `K ≥ 2` of moments. -/
theorem never (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {a : ι → V →L[ℂ] V} {w : ι → ℝ} (small : ∀ i, ‖a i‖ ≤ 1) (rate : ∀ i, Rate go (a i) (w i))
    (differ : Function.Injective w) : accord a Ψ ≤ 1 / Fintype.card ι := by
  have s : ∑ i, ∑ j, (⟪a i Ψ, a j Ψ⟫_ℂ).re ≤ Fintype.card ι := by
    calc _ = ∑ i, ‖a i Ψ‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single i]
          · rw [← @inner_self_eq_norm_sq ℂ]; rfl
          · intro j _ hj
            rw [apart one rest (rate i) (rate j) fun e => hj (differ e).symm]; rfl
          · exact fun h => absurd (Finset.mem_univ i) h
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := (a i).le_of_opNorm_le (small i) Ψ
          rw [one, mul_one] at this
          exact pow_le_one₀ (norm_nonneg _) this
      _ = _ := by simp
  rw [accord]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with z | z
  · simp [z]
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast z
  rw [div_le_div_iff₀ (by positivity) p]
  nlinarith

/-- **A hand for every rate jumps.** Suppose a clock has a hand `a s` for every real number `s`, which turns at the rate `s r`, as `exp(i s X)` does for a reading `X` on a line that grows at the rate `r`. If nothing changes in the whole, every such hand with `s ≠ 0` moves the state by at least one. -/
theorem jumps (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {a : ℝ → V →L[ℂ] V} {r : ℝ} (runs : r ≠ 0) (rate : ∀ s, Rate go (a s) (s * r)) {s : ℝ} (hs : s ≠ 0) : 1 ≤ ‖a s Ψ - Ψ‖ := by
  have o : ⟪a s Ψ, Ψ⟫_ℂ = 0 := by
    have := apart one rest (rate s) (Rate.one (go := go)) (mul_ne_zero hs runs)
    simpa using this
  have := @norm_sub_sq ℂ V _ _ _ (a s Ψ) Ψ
  rw [o, one] at this
  have e : ‖a s Ψ - Ψ‖ ^ 2 = ‖a s Ψ‖ ^ 2 + 1 := by simpa using this
  nlinarith [norm_nonneg (a s Ψ - Ψ), sq_nonneg ‖a s Ψ‖]

/-- **No reading on a line in a state without change.** There is no clock whose reading is an observable on a line that grows at a fixed rate `r ≠ 0`: its hands `a s = exp(i s X)` would turn at the rates `s r` and `a s Ψ` would come near `Ψ` for small `s`. So in a state of length one in which nothing changes, a time on a line cannot be the reading of any clock. -/
theorem no_line (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) {a : ℝ → V →L[ℂ] V} {r : ℝ} (runs : r ≠ 0) (rate : ∀ s, Rate go (a s) (s * r))
    (zero : a 0 Ψ = Ψ) (near : ContinuousAt (fun s => a s Ψ) 0) : False := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp near 1 one_pos
  have := h (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [dist_eq_norm] at this
  simp only [zero] at this
  exact absurd (jumps one rest runs rate (s := δ / 2) (by positivity)) (not_le.mpr this)

theorem pow_small {M : V →L[ℂ] V} (h : ‖M‖ ≤ 1) (n : ℕ) : ‖M ^ n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) h)

variable [CompleteSpace V]

omit [Fintype ι] in
/-- Powers of the hands of different clocks, each with a zero point of its own, can still be used in any order. -/
theorem separate_pow {a : ι → V →L[ℂ] V} (h : Separate a) (m : ι → ℕ) (u : ι → ℂ) : Separate fun i => u i • a i ^ m i := fun i j hij => by
  have c : Commute (a i ^ m i) (adjoint (a j) ^ m j) := Commute.pow_pow (h i j hij) _ _
  have e : adjoint (u j • a j ^ m j) = conj (u j) • adjoint (a j) ^ m j := by
    rw [map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint, star_pow]; rfl
  show u i • a i ^ m i * adjoint (u j • a j ^ m j) = adjoint (u j • a j ^ m j) * u i • a i ^ m i
  rw [e, smul_mul_smul_comm, smul_mul_smul_comm, c.eq, mul_comm]

/-- The opposite hand turns the other way, if the movement can be undone. -/
theorem Rate.opposite {M : V →L[ℂ] V} {w : ℝ} (h : Rate go M w) (onto : ∀ t, Function.Surjective (go t)) : Rate go (adjoint M) (-w) := fun t v => by
  refine ext_inner_right ℂ fun x => ?_
  obtain ⟨y, rfl⟩ := onto t x
  have l : ⟪adjoint M (go t v), go t y⟫_ℂ = turn (w * t) * ⟪v, M y⟫_ℂ := by
    rw [adjoint_inner_left, h t y, inner_smul_right, (go t).inner_map_map]
  have r : ⟪turn (-w * t) • go t (adjoint M v), go t y⟫_ℂ = turn (w * t) * ⟪v, M y⟫_ℂ := by
    rw [inner_smul_left, (go t).inner_map_map, adjoint_inner_left, neg_mul, turn_conj, neg_neg]
  rw [l, r]

omit [Fintype ι] in
/-- **Hands of unknown rates that agree have one rate.** The hands `b i` may be anything that turns at some rate `w i`: a hand of clock `i`, a number of steps of it, or steps of one of its hands against steps of another, which turn at the difference of the rates. If the hand `b i₀` runs and agrees at least a little with every other hand, then all rates are the rate of `b i₀`, and the hands are those of a universe without change in the sense of `OneTime`. -/
theorem settled {b : ι → V →L[ℂ] V} {w : ι → ℝ} (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (small : ∀ i, ‖b i‖ ≤ 1) (separate : Separate b) (rate : ∀ i, Rate go (b i) (w i))
    (i₀ : ι) (runs : w i₀ ≠ 0) (agree : ∀ i, ⟪b i₀ Ψ, b i Ψ⟫_ℂ ≠ 0) : (∀ i, w i = w i₀) ∧ Timeless go b (w i₀) Ψ := by
  have r : ∀ i, w i = w i₀ := fun i => by
    by_contra ne
    exact agree i (apart one rest (rate i₀) (rate i) fun e => ne e.symm)
  exact ⟨r, one, rest, small, separate, fun t i v => by have := rate i t v; rwa [r i] at this, runs⟩

omit [Fintype ι] in
/-- **One time for clocks of different kinds.** Clock `i` has a hand `a i` that turns at a rate `ω i`. Nobody says what the rates and the zero points are. An observer compares `m i` steps of each hand, with a zero point `u i` of his choice. Suppose the steps of one clock `i₀` agree at least a little with those of every other clock. Then the rates are fixed: `m i · ω i` is the same number `w` for all clocks. And the hands `u i • a i ^ m i` are the hands of a universe without change in the sense of `OneTime`, with the one rate `w`. So if their pairs agree with more than `(K - 1) / N`, the state is an equal sum of `K` moments, and the movement by the time `t` takes the moment `θ` to the moment `θ + w t`. -/
theorem emerges {a : ι → V →L[ℂ] V} {ω : ι → ℝ} (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (rate : ∀ i, Rate go (a i) (ω i))
    (m : ι → ℕ) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (i₀ : ι) (runs : m i₀ * ω i₀ ≠ 0) (agree : ∀ i, ⟪(a i₀ ^ m i₀) Ψ, (a i ^ m i) Ψ⟫_ℂ ≠ 0) :
    (∀ i, m i * ω i = m i₀ * ω i₀) ∧ Timeless go (fun i => u i • a i ^ m i) (m i₀ * ω i₀) Ψ := by
  have r : ∀ i, m i * ω i = m i₀ * ω i₀ := fun i => (comes_out one rest (rate i₀) (rate i) (agree i)).symm
  refine ⟨r, one, rest, fun i => ?_, separate_pow separate m u, fun t i v => ?_, runs⟩
  · rw [norm_smul, hu, one_mul]
    exact pow_small (small i) _
  · have := ((rate i).pow (m i)).smul (u i) t v
    rwa [r i] at this

/-- The same with the moments written out. -/
theorem moments {a : ι → V →L[ℂ] V} {ω : ι → ℝ} (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (rate : ∀ i, Rate go (a i) (ω i))
    (m : ι → ℕ) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (i₀ : ι) (runs : m i₀ * ω i₀ ≠ 0) (agree : ∀ i, ⟪(a i₀ ^ m i₀) Ψ, (a i ^ m i) Ψ⟫_ℂ ≠ 0)
    {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord (fun i => u i • a i ^ m i) Ψ) :
    Orthonormal ℂ (fun k : Fin K => moment (fun i => u i • a i ^ m i) Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i => u i • a i ^ m i) Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (moment (fun i => u i • a i ^ m i) Ψ K θ) = p • moment (fun i => u i • a i ^ m i) Ψ K (θ + m i₀ * ω i₀ * t) := by
  have h := (emerges one rest small separate rate m u hu i₀ runs agree).2.emerges hK hc
  exact ⟨h.1, h.2.1, h.2.2.1⟩

#print axioms turn_zero
#print axioms turn_conj
#print axioms turn_mul_conj
#print axioms Rate.one
#print axioms Rate.mul
#print axioms Rate.pow
#print axioms Rate.smul
#print axioms Rate.add
#print axioms Rate.back
#print axioms apart
#print axioms comes_out
#print axioms no_measure
#print axioms never
#print axioms jumps
#print axioms no_line
#print axioms pow_small
#print axioms separate_pow
#print axioms Rate.opposite
#print axioms settled
#print axioms emerges
#print axioms moments
end Assorted
