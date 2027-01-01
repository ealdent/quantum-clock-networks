import OneTime
import Forced

/- **What a division into parts can change about time, and what it cannot.** An energy and one unchanging state are given, and nobody says what the parts of the universe are. Every unitary map `W` of the whole that commutes with the movement and keeps the state is a change of description: it changes nothing of what is given, and it takes a division into parts to another division. Two crowds of clocks from any two divisions are compared here. If both have a time with `K` moments, then a change of description takes the one time to the other. So there is only one time up to a change of description, and nothing that is given decides between the divisions. -/
namespace Retold
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section turnover

/-- The map that takes away from `z` its part along `x - y`, times a number. -/
noncomputable def step (x y : V) : V →ₗ[ℂ] V where
  toFun z := z - ((1 - ⟪y, x⟫_ℂ)⁻¹ * ⟪x - y, z⟫_ℂ) • (x - y)
  map_add' z w := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c z := by rw [inner_smul_right, RingHom.id_apply, smul_sub c z, smul_smul]; congr 2; ring

theorem step_apply (x y z : V) : step x y z = z - ((1 - ⟪y, x⟫_ℂ)⁻¹ * ⟪x - y, z⟫_ℂ) • (x - y) := rfl

/-- What is orthogonal to `x - y` stays. -/
theorem step_stays {x y z : V} (h : ⟪x - y, z⟫_ℂ = 0) : step x y z = z := by rw [step_apply, h, mul_zero, zero_smul, sub_zero]

theorem gap {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x - y, x - y⟫_ℂ = (1 - ⟪y, x⟫_ℂ) + (1 - ⟪x, y⟫_ℂ) := by
  have a : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have b : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, a, b]
  ring

/-- For two states of length one, `x` goes to `y`. -/
theorem step_takes {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : step x y x = y := by
  rcases eq_or_ne (1 - ⟪y, x⟫_ℂ) 0 with h | h
  · have g := gap hx hy
    have h' : 1 - ⟪x, y⟫_ℂ = 0 := by
      have := congrArg conj h
      simpa using this
    rw [h, h', add_zero, inner_self_eq_zero, sub_eq_zero] at g
    rw [g, step_apply, sub_self, smul_zero, sub_zero]
  · have e : ⟪x - y, x⟫_ℂ = 1 - ⟪y, x⟫_ℂ := by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hx]
      simp
    rw [step_apply, e, inv_mul_cancel₀ h, one_smul]
    abel

theorem step_back {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : V) : step y x (step x y z) = z := by
  have g := gap hx hy
  rcases eq_or_ne (1 - ⟪y, x⟫_ℂ) 0 with h | h
  · have h' : 1 - ⟪x, y⟫_ℂ = 0 := by
      have := congrArg conj h
      simpa using this
    rw [step_apply, step_apply, h, h']
    simp
  · have h' : 1 - ⟪x, y⟫_ℂ ≠ 0 := fun k => h (by
      have := congrArg conj k
      simpa using this)
    have s : ∀ w : V, ⟪y - x, w⟫_ℂ • (y - x) = ⟪x - y, w⟫_ℂ • (x - y) := fun w => by
      rw [← neg_sub x y, inner_neg_left, neg_smul_neg]
    have s' : step y x (step x y z) = step x y z - ((1 - ⟪x, y⟫_ℂ)⁻¹ * ⟪x - y, step x y z⟫_ℂ) • (x - y) := by
      rw [step_apply y x, mul_smul, s, ← mul_smul]
    rw [s', step_apply x y z, inner_sub_right, inner_smul_right, g, sub_sub, ← add_smul]
    have : (1 - ⟪y, x⟫_ℂ)⁻¹ * ⟪x - y, z⟫_ℂ + (1 - ⟪x, y⟫_ℂ)⁻¹ * (⟪x - y, z⟫_ℂ - (1 - ⟪y, x⟫_ℂ)⁻¹ * ⟪x - y, z⟫_ℂ * (1 - ⟪y, x⟫_ℂ + (1 - ⟪x, y⟫_ℂ))) = 0 := by
      field_simp
      ring
    rw [this, zero_smul, sub_zero]

theorem step_inner (x y z w : V) : ⟪step x y z, w⟫_ℂ = ⟪z, step y x w⟫_ℂ := by
  rw [step_apply, step_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ← neg_sub x y]
  simp only [inner_neg_left, inner_neg_right, map_mul, map_inv₀, map_sub, map_one, inner_conj_symm]
  ring

/-- **A unitary map that takes `x` to `y`** and leaves everything alone that is orthogonal to `x - y`. -/
noncomputable def carry (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : V ≃ₗᵢ[ℂ] V where
  toLinearEquiv := LinearEquiv.ofLinear (step x y) (step y x) (LinearMap.ext fun z => step_back hy hx z) (LinearMap.ext fun z => step_back hx hy z)
  norm_map' z := by
    show ‖step x y z‖ = ‖z‖
    have e : ⟪step x y z, step x y z⟫_ℂ = ⟪z, z⟫_ℂ := by rw [step_inner, step_back hx hy]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have : ‖step x y z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem carry_apply {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : V) : carry x y hx hy z = step x y z := rfl

/-- If a movement changes `x` and `y` by the same phase, it can be done before or after. -/
theorem step_law {U : V →ₗᵢ[ℂ] V} {p : ℂ} (hp : ‖p‖ = 1) {x y : V} (hx : U x = p • x) (hy : U y = p • y) (z : V) : step x y (U z) = U (step x y z) := by
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; simp
  have hv : U (x - y) = p • (x - y) := by rw [map_sub, hx, hy, smul_sub]
  have i : conj p * ⟪x - y, U z⟫_ℂ = ⟪x - y, z⟫_ℂ := by rw [← U.inner_map_map (x - y) z, hv, inner_smul_left]
  have j : ⟪x - y, U z⟫_ℂ = p * ⟪x - y, z⟫_ℂ := by rw [← i, ← mul_assoc, mul_comm p, pp, one_mul]
  rw [step_apply, step_apply, map_sub, map_smul, hv, j, smul_smul]
  congr 2
  ring

/-- States that a movement changes by different phases are orthogonal. -/
theorem differ {U : V →ₗᵢ[ℂ] V} {p q : ℂ} {x y : V} (hx : U x = p • x) (hy : U y = q • y) (h : conj p * q ≠ 1) : ⟪x, y⟫_ℂ = 0 := by
  have i := U.inner_map_map x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at i
  have : (conj p * q - 1) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, one_mul, i, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
end turnover

variable {go : ℝ → V →ₗᵢ[ℂ] V} {ω : ℝ} {Ψ : V} {K : ℕ}

/-- A change of description. It commutes with the movement of the whole, so it keeps the energy, and it keeps the state. -/
structure Same (go : ℝ → V →ₗᵢ[ℂ] V) (Ψ : V) (W : V ≃ₗᵢ[ℂ] V) : Prop where
  law : ∀ t v, W (go t v) = go t (W v)
  state : W Ψ = Ψ

/-- States `r 0, …, r (K - 1)` of length one. The first is the state of the whole, and each has an energy that is lower by `ω` than the one before. -/
structure Ladder (go : ℝ → V →ₗᵢ[ℂ] V) (ω : ℝ) (Ψ : V) (K : ℕ) (r : ℕ → V) : Prop where
  zero : r 0 = Ψ
  one : ∀ l < K, ‖r l‖ = 1
  rate : ∀ l < K, ∀ t (p : ℂ), go t Ψ = p • Ψ → go t (r l) = (p * conj (turn (ω * t)) ^ l) • r l

/-- The moments that belong to a ladder. -/
noncomputable def history (r : ℕ → V) (K : ℕ) (θ : ℝ) : V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (turn θ) ^ l • r l

theorem phase_norm {t : ℝ} {p : ℂ} (one : ‖Ψ‖ = 1) (hp : go t Ψ = p • Ψ) (l : ℕ) : ‖p * conj (turn (ω * t)) ^ l‖ = 1 := by
  have := (go t).norm_map Ψ
  rw [hp, norm_smul, one, mul_one] at this
  rw [norm_mul, norm_pow, RCLike.norm_conj, turn_norm, one_pow, mul_one, this]

/-- States whose energies lie a different number of steps `ω` below that of `Ψ` are orthogonal. -/
theorem steps (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) {x y : V} {l k : ℕ} (hx : ∀ t (p : ℂ), go t Ψ = p • Ψ → go t x = (p * conj (turn (ω * t)) ^ l) • x)
    (hy : ∀ t (p : ℂ), go t Ψ = p • Ψ → go t y = (p * conj (turn (ω * t)) ^ k) • y) (n : l ≠ k) : ⟪x, y⟫_ℂ = 0 := by
  have d : (l : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n)
  set t : ℝ := Real.pi / (ω * (l - k)) with ht
  obtain ⟨p, hp⟩ := rest t
  have pn : ‖p‖ = 1 := by simpa using phase_norm (ω := ω) one hp 0
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  refine differ (hx t p hp) (hy t p hp) ?_
  have c : ∀ n : ℕ, turn (ω * t) ^ n = turn (n * (ω * t)) := fun n => by
    rw [turn, turn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have m : turn (l * (ω * t)) * conj (turn (k * (ω * t))) = -1 := by
    have : conj (turn (k * (ω * t))) = turn (-(k * (ω * t))) := by
      rw [turn, turn, ← Complex.exp_conj]
      simp
    rw [this, mul_comm, ← turn_add, show l * (ω * t) + -(k * (ω * t)) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
  have e : conj (p * conj (turn (ω * t)) ^ l) * (p * conj (turn (ω * t)) ^ k) = -1 := by
    rw [map_mul, map_pow, Complex.conj_conj, ← map_pow, c, c]
    calc _ = (conj p * p) * (turn (l * (ω * t)) * conj (turn (k * (ω * t)))) := by ring
      _ = -1 := by rw [pp, one_mul, m]
  rw [e]
  norm_num

/-- Different steps of two ladders are orthogonal. -/
theorem levels (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) {r r' : ℕ → V} (h : Ladder go ω Ψ K r) (h' : Ladder go ω Ψ K r') {l k : ℕ} (hl : l < K) (hk : k < K) (n : l ≠ k) :
    ⟪r l, r' k⟫_ℂ = 0 := steps one rest runs (h.rate l hl) (h'.rate k hk) n

/-- **Any two ladders are the same up to a change of description.** -/
theorem climb (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) {r r' : ℕ → V} (h : Ladder go ω Ψ K r) (h' : Ladder go ω Ψ K r') {n : ℕ} (hn : n ≤ K) :
    ∃ W : V ≃ₗᵢ[ℂ] V, (∀ t v, W (go t v) = go t (W v)) ∧ (∀ l < n, W (r l) = r' l) ∧ ∀ z, (∀ l < n, ⟪r l - r' l, z⟫_ℂ = 0) → W z = z := by
  induction n with
  | zero => exact ⟨LinearIsometryEquiv.refl ℂ V, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨W, w1, w2, w3⟩ := ih (by omega)
    have hn' : n < K := by omega
    refine ⟨W.trans (carry (r n) (r' n) (h.one n hn') (h'.one n hn')), fun t v => ?_, fun l hl => ?_, fun z hz => ?_⟩
    · obtain ⟨p, hp⟩ := rest t
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, w1, carry_apply, carry_apply]
      exact step_law (phase_norm (ω := ω) one hp n) (h.rate n hn' t p hp) (h'.rate n hn' t p hp) _
    · rw [LinearIsometryEquiv.trans_apply, carry_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with k | k
      · rw [w2 l k]
        apply step_stays
        rw [inner_sub_left, levels one rest runs h h' hn' (by omega) (by omega), levels one rest runs h' h' hn' (by omega) (by omega), sub_zero]
      · subst k
        rw [w3 _ fun k hk => ?_, step_takes (h.one l hn') (h'.one l hn')]
        rw [inner_sub_left, levels one rest runs h h (by omega) hn' (by omega), levels one rest runs h' h (by omega) hn' (by omega), sub_zero]
    · rw [LinearIsometryEquiv.trans_apply, w3 z fun l hl => hz l (by omega), carry_apply]
      exact step_stays (hz n (by omega))

variable [CompleteSpace V] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {a : ι → V →L[ℂ] V} {b : ι' → V →L[ℂ] V}

omit [CompleteSpace V] in
/-- The steps of any operator that turns at the rate `ω` are a ladder, as long as they do not vanish. -/
theorem ladder_of {M : V →L[ℂ] V} (one : ‖Ψ‖ = 1) (ticks : ∀ t v, M (go t v) = turn (ω * t) • go t (M v)) (pos : ∀ l < K, 0 < ‖(M ^ l) Ψ‖) : Ladder go ω Ψ K (rung M Ψ) where
  zero := by simp [rung, one]
  one l hl := rung_norm (pos l hl)
  rate l _ t p hp := by
    have uu : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
    have h' : ∀ v, go t (M v) = conj (turn (ω * t)) • M (go t v) := fun v => by rw [ticks, smul_smul, uu, one_smul]
    have e : ∀ n : ℕ, go t ((M ^ n) Ψ) = (p * conj (turn (ω * t)) ^ n) • (M ^ n) Ψ := fun n => by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        have s : (M ^ (n + 1)) Ψ = M ((M ^ n) Ψ) := by rw [pow_succ']; rfl
        rw [s, h', ih, map_smul, smul_smul]
        congr 1
        ring
    rw [rung, map_smul, e, smul_comm]

/-- The steps of the average hand of a crowd that agrees are a ladder. -/
theorem ladder (h : Timeless go a ω Ψ) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) : Ladder go ω Ψ K (rung (mean a) Ψ) :=
  ladder_of h.one h.mean_ticks fun _ hl => lives h.one (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) (mean_calm a h.small h.separate) (by rwa [mean_sq, ← div_eq_mul_inv]) hl

omit [CompleteSpace V] in
theorem moment_history (a : ι → V →L[ℂ] V) (Ψ : V) (K : ℕ) (θ : ℝ) : moment a Ψ K θ = history (rung (mean a) Ψ) K θ := rfl

omit [CompleteSpace V] in
theorem history_moves (W : V ≃ₗᵢ[ℂ] V) {r r' : ℕ → V} (h : ∀ l < K, W (r l) = r' l) (θ : ℝ) : W (history r K θ) = history r' K θ := by
  rw [history, history, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [map_smul, h l (Finset.mem_range.mp hl)]

/-- **There is only one time, up to a change of description.** The universe never changes, and it is divided into parts in two ways that need not have anything to do with each other. Each division has a crowd of clocks with the rate `ω`, and each crowd agrees so well that it shows `K` moments. Then there is a change of description that keeps the energy and the state of the universe, and that takes every moment of the first time to the same moment of the second time. The two crowds may have different numbers of clocks.

So the parts add nothing to the time itself. The moments of the one division are the moments of the other under another name, and the energy leads from moment to moment in both. And nothing that is given by the energy and the state alone can tell the two times apart. -/
theorem one_time (h : Timeless go a ω Ψ) (h' : Timeless go b ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) (hc' : (K - 1 : ℝ) / Fintype.card ι' < accord b Ψ) :
    ∃ W : V ≃ₗᵢ[ℂ] V, Same go Ψ W ∧ ∀ θ, W (moment a Ψ K θ) = moment b Ψ K θ := by
  have l := ladder h hc
  have l' := ladder h' hc'
  obtain ⟨W, w1, w2, -⟩ := climb h.one h.rest h.runs l l' le_rfl
  refine ⟨W, ⟨w1, ?_⟩, history_moves W w2⟩
  have := w2 0 (Nat.pos_of_ne_zero hK)
  rwa [l.zero, l'.zero] at this

/-- **The energy and the state do not decide.** Let `P` be anything that can be said about moments in terms of the energy and the state alone, so that it stays true under every change of description. If it is true for the time of one crowd in one division, it is true for the time of every other crowd in every other division. -/
theorem undecided (h : Timeless go a ω Ψ) (h' : Timeless go b ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) (hc' : (K - 1 : ℝ) / Fintype.card ι' < accord b Ψ)
    (P : (ℝ → V) → Prop) (hP : ∀ W, Same go Ψ W → ∀ Φ, P Φ → P fun θ => W (Φ θ)) : P (moment a Ψ K) ↔ P (moment b Ψ K) := by
  constructor
  · intro p
    obtain ⟨W, w, e⟩ := one_time h h' hK hc hc'
    have := hP W w _ p
    rwa [show (fun θ => W (moment a Ψ K θ)) = moment b Ψ K from funext e] at this
  · intro p
    obtain ⟨W, w, e⟩ := one_time h' h hK hc' hc
    have := hP W w _ p
    rwa [show (fun θ => W (moment b Ψ K θ)) = moment a Ψ K from funext e] at this

/-- The clocks of the division that a change of description makes out of the first one. -/
noncomputable def moved (W : V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (i : ι) : V →L[ℂ] V := (W : V →L[ℂ] V) ∘L a i ∘L (W.symm : V →L[ℂ] V)

omit [CompleteSpace V] [Fintype ι] in
theorem moved_apply (W : V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (i : ι) (v : V) : moved W a i v = W (a i (W.symm v)) := rfl

omit [CompleteSpace V] in
theorem moved_mean (W : V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (v : V) : mean (moved W a) v = W (mean a (W.symm v)) := by
  simp only [mean_apply, moved_apply, map_smul, map_sum]

omit [CompleteSpace V] in
/-- The clocks of the moved division agree in `Ψ` as well as the first clocks agree in the state from before the move. -/
theorem moved_accord (W : V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (Ψ : V) : accord (moved W a) Ψ = accord a (W.symm Ψ) := by
  rw [← mean_sq, ← mean_sq, moved_mean, W.norm_map]

omit [Fintype ι] in
theorem moved_adjoint (W : V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (i : ι) (v : V) : adjoint (moved W a i) v = W (adjoint (a i) (W.symm v)) := by
  refine ext_inner_left ℂ fun w => ?_
  rw [adjoint_inner_right, moved_apply, ← W.symm.inner_map_map, W.symm_apply_apply, ← adjoint_inner_right, ← W.inner_map_map, W.apply_symm_apply]

omit [Fintype ι] in
/-- The moved division has clocks that run in the same way. -/
theorem moved_timeless (h : Timeless go a ω Ψ) {W : V ≃ₗᵢ[ℂ] V} (law : ∀ t v, W (go t v) = go t (W v)) : Timeless go (moved W a) ω Ψ where
  one := h.one
  rest := h.rest
  small i := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [moved_apply, W.norm_map]
    have := (a i).le_of_opNorm_le (h.small i) (W.symm v)
    rwa [W.symm.norm_map] at this
  separate i j hij := by
    ext v
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, moved_adjoint, moved_apply, moved_apply, moved_adjoint, W.symm_apply_apply, W.symm_apply_apply]
    exact congrArg (fun T : V →L[ℂ] V => W (T (W.symm v))) (h.separate i j hij)
  ticks t i v := by
    have s : W.symm (go t v) = go t (W.symm v) := by
      apply W.injective
      rw [law, W.apply_symm_apply, W.apply_symm_apply]
    rw [moved_apply, moved_apply, s, h.ticks, map_smul, law]
  runs := h.runs

omit [CompleteSpace V] in
/-- The time of the moved crowd is the moved time. -/
theorem moved_moment {W : V ≃ₗᵢ[ℂ] V} (state : W Ψ = Ψ) (a : ι → V →L[ℂ] V) (K : ℕ) (θ : ℝ) : moment (moved W a) Ψ K θ = W (moment a Ψ K θ) := by
  have s : W.symm Ψ = Ψ := by rw [← state, W.symm_apply_apply, state]
  have e : ∀ l : ℕ, (mean (moved W a) ^ l) Ψ = W ((mean a ^ l) Ψ) := fun l => by
    induction l with
    | zero => exact state.symm
    | succ l ih =>
      have s1 : (mean (moved W a) ^ (l + 1)) Ψ = mean (moved W a) ((mean (moved W a) ^ l) Ψ) := by rw [pow_succ']; rfl
      have s2 : (mean a ^ (l + 1)) Ψ = mean a ((mean a ^ l) Ψ) := by rw [pow_succ']; rfl
      rw [s1, ih, moved_mean, W.symm_apply_apply, s2]
  rw [moment_history, moment_history]
  refine (history_moves W (fun l _ => ?_) θ).symm
  rw [rung, rung, map_smul, e, W.norm_map]

/-- **Every possible time is shown by some division.** Let a crowd in one division show `K` moments. Take any other sequence of moments: any states of length one, the first being the state of the universe, each with an energy that is lower by `ω`. Then another division of the same universe, with the same energy and the same state, has a crowd with the same number of clocks that agree exactly as well, and this crowd shows exactly these other moments.

So a critic is right about this: the energy and the state do not say what is the case at which moment. This comes in with the parts. -/
theorem any (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) {r : ℕ → V} (hr : Ladder go ω Ψ K r) :
    ∃ W : V ≃ₗᵢ[ℂ] V, Same go Ψ W ∧ Timeless go (moved W a) ω Ψ ∧ accord (moved W a) Ψ = accord a Ψ ∧ ∀ θ, moment (moved W a) Ψ K θ = history r K θ := by
  have l := ladder h hc
  obtain ⟨W, w1, w2, -⟩ := climb h.one h.rest h.runs l hr le_rfl
  have state : W Ψ = Ψ := by
    have := w2 0 (Nat.pos_of_ne_zero hK)
    rwa [l.zero, hr.zero] at this
  have s : W.symm Ψ = Ψ := by rw [← state, W.symm_apply_apply, state]
  exact ⟨W, ⟨w1, state⟩, moved_timeless h w1, by rw [moved_accord, s], fun θ => by rw [moved_moment state, moment_history]; exact history_moves W w2 θ⟩

/-- **Two divisions with times that have nothing to do with each other.** Let a crowd agree, and let there be one more state `y` with the energy to which the hands lead, orthogonal to what the average hand makes of the state. Then another division of the same universe has a crowd with equally many clocks that agree exactly as well, and the two crowds do not agree with each other at all. -/
theorem another (h : Timeless go a ω Ψ) (hc : (2 - 1 : ℝ) / Fintype.card ι < accord a Ψ) {y : V} (y1 : ‖y‖ = 1) (hy : ∀ t (p : ℂ), go t Ψ = p • Ψ → go t y = (p * conj (turn (ω * t))) • y) (orth : ⟪mean a Ψ, y⟫_ℂ = 0) :
    ∃ W : V ≃ₗᵢ[ℂ] V, Same go Ψ W ∧ Timeless go (moved W a) ω Ψ ∧ accord (moved W a) Ψ = accord a Ψ ∧ ⟪mean a Ψ, mean (moved W a) Ψ⟫_ℂ = 0 := by
  have l := ladder (K := 2) h (by exact_mod_cast hc)
  let r : ℕ → V := fun n => if n = 0 then Ψ else y
  have hr : Ladder go ω Ψ 2 r := by
    refine ⟨if_pos rfl, fun l hl => ?_, fun l hl t p hp => ?_⟩
    · rcases l with _ | l
      · simpa [r] using h.one
      · simpa [r] using y1
    · rcases l with _ | _ | l
      · simpa [r] using hp
      · simpa [r] using hy t p hp
      · omega
  obtain ⟨W, w1, w2, -⟩ := climb h.one h.rest h.runs l hr le_rfl
  have state : W Ψ = Ψ := by
    have := w2 0 two_pos
    rwa [l.zero, hr.zero] at this
  have s : W.symm Ψ = Ψ := by rw [← state, W.symm_apply_apply, state]
  refine ⟨W, ⟨w1, state⟩, moved_timeless h w1, by rw [moved_accord, s], ?_⟩
  have p : 0 < ‖(mean a ^ 1) Ψ‖ := lives h.one (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) (mean_calm a h.small h.separate) (by rwa [mean_sq, ← div_eq_mul_inv, Nat.cast_two]) one_lt_two
  have e : mean a Ψ = ((‖(mean a ^ 1) Ψ‖ : ℝ) : ℂ) • rung (mean a) Ψ 1 := by
    rw [rung, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ p.ne', Complex.ofReal_one, one_smul, pow_one]
  have w : W (rung (mean a) Ψ 1) = y := by simpa [r] using w2 1 one_lt_two
  rw [moved_mean, s]
  conv_lhs => rw [show W (mean a Ψ) = ((‖(mean a ^ 1) Ψ‖ : ℝ) : ℂ) • y by rw [e, map_smul, w]]
  rw [inner_smul_right, orth, mul_zero]

omit [CompleteSpace V] in
/-- **Divisions near one another show the same time.** If a change of description moves every state by at most `δ` times its length, the average hands of the two divisions differ by at most `2 δ`. This holds at every moment. -/
theorem nearby (ha : ∀ i, ‖a i‖ ≤ 1) (W : V ≃ₗᵢ[ℂ] V) {δ : ℝ} (hδ : ∀ v, ‖W v - v‖ ≤ δ * ‖v‖) (v : V) : ‖mean (moved W a) v - mean a v‖ ≤ 2 * δ * ‖v‖ := by
  have m : ∀ x, ‖mean a x‖ ≤ ‖x‖ := fun x => ((mean a).le_of_opNorm_le (mean_le a ha) x).trans_eq (one_mul _)
  have δ0 : 0 ≤ δ * ‖v‖ := (norm_nonneg _).trans (hδ v)
  have s : ‖W.symm v - v‖ ≤ δ * ‖v‖ := by
    rw [← W.norm_map, map_sub, W.apply_symm_apply, norm_sub_rev]
    exact hδ v
  have e : mean (moved W a) v - mean a v = (W (mean a (W.symm v)) - mean a (W.symm v)) + mean a (W.symm v - v) := by
    rw [moved_mean, map_sub]
    abel
  have k : δ * ‖mean a (W.symm v)‖ ≤ δ * ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with z | z
    · have : v = 0 := norm_eq_zero.mp z.symm
      simp [this]
    · have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_left δ0 z
      exact mul_le_mul_of_nonneg_left ((m _).trans_eq (W.symm.norm_map v)) d0
  rw [e]
  calc _ ≤ δ * ‖mean a (W.symm v)‖ + ‖W.symm v - v‖ := (norm_add_le _ _).trans (add_le_add (hδ _) (m _))
    _ ≤ δ * ‖v‖ + δ * ‖v‖ := add_le_add k s
    _ = _ := by ring

omit [CompleteSpace V] in
/-- **A division with an unrelated time is far away.** If the crowds of two divisions agree equally well and not at all with each other, the change of description between them moves some state by at least `√(c / 2)` times its length. -/
theorem far (ha : ∀ i, ‖a i‖ ≤ 1) (one : ‖Ψ‖ = 1) (W : V ≃ₗᵢ[ℂ] V) (same : accord (moved W a) Ψ = accord a Ψ) (none : ⟪mean a Ψ, mean (moved W a) Ψ⟫_ℂ = 0) {δ : ℝ} (hδ : ∀ v, ‖W v - v‖ ≤ δ * ‖v‖) : accord a Ψ ≤ 2 * δ ^ 2 := by
  have n := nearby ha W hδ Ψ
  rw [one, mul_one] at n
  have e : ‖mean (moved W a) Ψ - mean a Ψ‖ ^ 2 = 2 * accord a Ψ := by
    rw [norm_sub_rev, @norm_sub_sq ℂ, none, mean_sq, mean_sq, same]
    simp
    ring
  have : ‖mean (moved W a) Ψ - mean a Ψ‖ ^ 2 ≤ (2 * δ) ^ 2 := by gcongr
  rw [e] at this
  linarith

/-- **If the clocks exchange energy, the agreement does not depend on the division.** Every change of description that keeps the energy of the exchange leads to a division in which the clocks agree exactly as well. -/
theorem by_exchange (W : V ≃ₗᵢ[ℂ] V) {J : ℝ} (hJ : J ≠ 0) (keep : ∀ v, W (Forced.exchange a J v) = Forced.exchange a J (W v)) : accord (moved W a) Ψ = accord a Ψ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with n | n
  · simp [accord, n]
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast n.ne'
  have e : ⟪W.symm Ψ, Forced.exchange a J (W.symm Ψ)⟫_ℂ = ⟪Ψ, Forced.exchange a J Ψ⟫_ℂ := by
    rw [← W.inner_map_map, keep, W.apply_symm_apply]
  have p := congrArg Complex.re e
  rw [Forced.price, Forced.price] at p
  rw [moved_accord]
  exact mul_left_cancel₀ (mul_ne_zero hJ N0) (neg_injective p)

#print axioms step_apply
#print axioms step_stays
#print axioms gap
#print axioms step_takes
#print axioms step_back
#print axioms step_inner
#print axioms carry_apply
#print axioms step_law
#print axioms differ
#print axioms phase_norm
#print axioms steps
#print axioms levels
#print axioms climb
#print axioms ladder_of
#print axioms ladder
#print axioms moment_history
#print axioms history_moves
#print axioms one_time
#print axioms undecided
#print axioms moved_apply
#print axioms moved_mean
#print axioms moved_accord
#print axioms moved_adjoint
#print axioms moved_timeless
#print axioms moved_moment
#print axioms any
#print axioms another
#print axioms nearby
#print axioms far
#print axioms by_exchange
end Retold
