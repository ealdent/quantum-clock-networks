import Unfolds

/- **Clocks that run only nearly evenly, in a state that hardly changes.** In `Unfolds` the law turns each hand at exactly one rate, and it does nothing at all to the state of the whole. Real clocks gain and lose a little. This page allows both errors: `ρ` for the state and `γ` for the hands. They are kept apart, because the state may change much more than the hands go wrong. A history still comes out, and it follows the law up to an error that is computed. -/
namespace Loosely
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- **Real clocks in a state that hardly changes.** To the clocks that agree (`Agree`) a law is added.

* `rest`: during the stretch `T` the law changes the state of the whole by at most `ρ`, up to a phase.
* `ticks`: the law turns the hand of each clock at the rate `ω`, up to `γ`. This is asked only in the state `Φ` and in what up to `K - 1` readings of the clocks make of it. -/
structure Loose (U : ℝ → V ≃ₗᵢ[ℂ] V) (b : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (T ω ρ γ δ ε : ℝ) : Prop extends Agree b Φ K δ ε where
  rest : ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s Φ - p • Φ‖ ≤ ρ
  ticks : ∀ s, 0 ≤ s → s < T → ∀ i, ∀ l < K, ‖b i (U s ((mean b ^ l) Φ)) - turn (ω * s) • U s (b i ((mean b ^ l) Φ))‖ ≤ γ
  runs : ω ≠ 0

/-- Clocks that run evenly in a state that does not change are a special case. -/
theorem even {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} {Φ : V} {K : ℕ} {ω δ ε : ℝ} (h : Crowd U b Φ K ω δ ε) (T : ℝ) : Loose U b Φ K T ω 0 0 δ ε where
  toAgree := h.toAgree
  rest s _ _ := by
    obtain ⟨p, p1, hp⟩ := h.phase s
    exact ⟨p, p1, by rw [hp, sub_self, norm_zero]⟩
  ticks s _ _ i l _ := by rw [h.ticks, sub_self, norm_zero]
  runs := h.runs

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} {Φ : V} {K : ℕ} {T ω ρ γ δ ε : ℝ}

/-- How far the law can lead away from the moments, all in all: `√K (ρ + (K - 1) γ / 2)`. -/
noncomputable def drift (K : ℕ) (ρ γ : ℝ) : ℝ := √K * (ρ + (K - 1) * γ / 2)

/-- If both errors are the same, this is `√K (K + 1) γ / 2`. -/
theorem drift_same (K : ℕ) (γ : ℝ) : drift K γ γ = √K * ((K + 1) * γ / 2) := by rw [drift]; ring

section loose
variable (h : Loose U b Φ K T ω ρ γ δ ε)
include h

omit [Fintype ι] h in
theorem turn_back (θ : ℝ) : conj (turn θ) * turn θ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp

theorem Loose.mean_ticks [Nonempty ι] {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) {l : ℕ} (hl : l < K) : ‖mean b (U s ((mean b ^ l) Φ)) - turn (ω * s) • U s (mean b ((mean b ^ l) Φ))‖ ≤ γ := by
  have r0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set x := (mean b ^ l) Φ with hx
  have e : mean b (U s x) - turn (ω * s) • U s (mean b x) = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (b i (U s x) - turn (ω * s) • U s (b i x)) := by
    rw [mean_apply, mean_apply, Finset.sum_sub_distrib, smul_sub, map_smul, map_sum, ← Finset.smul_sum, smul_comm (turn (ω * s))]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ r0]
  exact (norm_sum_le_of_le _ fun i _ => h.ticks s s0 sT i l hl).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

/-- What the law does to the state after `l` readings. The error `γ` is added once for each reading. -/
theorem Loose.follow [Nonempty ι] {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) {p : ℂ} (hp : ‖U s Φ - p • Φ‖ ≤ ρ) : ∀ l < K, ‖U s ((mean b ^ l) Φ) - (p * conj (turn (ω * s)) ^ l) • (mean b ^ l) Φ‖ ≤ ρ + l * γ := fun l => by
  induction l with
  | zero => intro _; simpa using hp
  | succ l ih =>
    intro hl
    have a := ih (by omega)
    have t := h.mean_ticks s0 sT (l := l) (by omega)
    set x := (mean b ^ l) Φ with hx
    set τ := turn (ω * s) with hτ
    have n : (mean b ^ (l + 1)) Φ = mean b x := by rw [pow_succ']; rfl
    have uu : conj τ * τ = 1 := turn_back _
    have τ1 : ‖conj τ‖ = 1 := by rw [RCLike.norm_conj]; exact turn_norm _
    have e : U s (mean b x) - (p * conj τ ^ (l + 1)) • mean b x = conj τ • mean b (U s x - (p * conj τ ^ l) • x) - conj τ • (mean b (U s x) - τ • U s (mean b x)) := by
      rw [map_sub, map_smul, smul_sub, smul_sub, smul_smul, smul_smul, uu, one_smul, pow_succ', show conj τ * (p * conj τ ^ l) = p * (conj τ * conj τ ^ l) by ring]
      abel
    rw [n, e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, τ1, one_mul, one_mul]
    have m := ((mean b).le_opNorm (U s x - (p * conj τ ^ l) • x)).trans (mul_le_of_le_one_left (norm_nonneg _) h.mean_small)
    push_cast
    linarith

/-- **The law comes along**, up to `drift K ρ γ`. -/
theorem Loose.moves [Nonempty ι] (hK : K ≠ 0) {s : ℝ} (s0 : 0 ≤ s) (sT : s < T) : ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖U s (ask (mean b) K z Φ) - p • ask (mean b) K (z * turn (ω * s)) Φ‖ ≤ drift K ρ γ := by
  obtain ⟨p, p1, hp⟩ := h.rest s s0 sT
  have r0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have q0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr r0
  refine ⟨p, p1, fun z hz => ?_⟩
  have e : U s (ask (mean b) K z Φ) - p • ask (mean b) K (z * turn (ω * s)) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • (U s ((mean b ^ l) Φ) - (p * conj (turn (ω * s)) ^ l) • (mean b ^ l) Φ) := by
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm p, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_sub, smul_smul, smul_smul, map_mul, mul_pow]
    congr 2
    ring
  have st : ∀ l ∈ Finset.range K, ‖conj z ^ l • (U s ((mean b ^ l) Φ) - (p * conj (turn (ω * s)) ^ l) • (mean b ^ l) Φ)‖ ≤ ρ + (l : ℝ) * γ := fun l hl => by
    rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
    exact h.follow s0 sT hp l (Finset.mem_range.mp hl)
  have c : ∑ l ∈ Finset.range K, (ρ + ((l : ℕ) : ℝ) * γ) = K * (ρ + (K - 1) * γ / 2) := by
    have := Finset.sum_range_id_mul_two K
    have c : ((∑ l ∈ Finset.range K, l : ℕ) : ℝ) * 2 = K * (K - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one]
    push_cast at c
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, eq_div_of_mul_eq two_ne_zero c]
    ring
  rw [e, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg q0.le, inv_mul_le_iff₀ q0]
  refine (norm_sum_le_of_le _ st).trans_eq ?_
  rw [c, drift, ← mul_assoc, Real.mul_self_sqrt r0.le]

section circle
variable [Fact (0 < T)]

/-- All moments weigh nearly the same. -/
theorem Loose.alike [Nonempty ι] (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (x y : ℝ) : ‖ask (mean b) K (turn y) Φ‖ ≤ ‖ask (mean b) K (turn x) Φ‖ + drift K ρ γ := by
  obtain ⟨m, hm⟩ := round
  have w := Anyhow.when_mem (((y - x) / ω : ℝ) : AddCircle T)
  obtain ⟨p, p1, hp⟩ := h.moves hK w.1 w.2
  have a := hp (turn x) (turn_norm x)
  have t : turn x * turn (ω * Anyhow.when (((y - x) / ω : ℝ) : AddCircle T)) = turn y := by
    rw [Anyhow.wrap hm (Anyhow.when_coe _), mul_div_cancel₀ _ h.runs, mul_comm, ← turn_add]
    congr 1
    ring
  rw [t] at a
  have n1 : ‖p • ask (mean b) K (turn y) Φ‖ = ‖ask (mean b) K (turn y) Φ‖ := by rw [norm_smul, p1, one_mul]
  have n2 := LinearIsometryEquiv.norm_map (U (Anyhow.when (((y - x) / ω : ℝ) : AddCircle T))) (ask (mean b) K (turn x) Φ)
  rw [← n1, ← n2]
  have := norm_sub_norm_le (p • ask (mean b) K (turn y) Φ) (U (Anyhow.when (((y - x) / ω : ℝ) : AddCircle T)) (ask (mean b) K (turn x) Φ))
  rw [norm_sub_rev] at this
  linarith

/-- How much a moment weighs: nearly one. -/
theorem Loose.weight [Nonempty ι] (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (fits : (K - 1) * δ + ε ≤ 1) (x : ℝ) : |‖ask (mean b) K (turn x) Φ‖ - 1| ≤ (K - 1) * δ + ε + drift K ρ γ := by
  have r0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  haveI : NeZero K := ⟨hK⟩
  set n := ‖ask (mean b) K (turn x) Φ‖ with hn
  set η := (K - 1 : ℝ) * δ + ε with hη
  have nn : 0 ≤ η := by
    have := h.pos'
    have := h.pos
    have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    have := mul_nonneg (sub_nonneg.mpr k1) ‹0 ≤ δ›
    linarith
  have mk : ∀ k : Fin K, mark K ^ (k : ℕ) = turn (2 * Real.pi * (k : ℕ) / K) := fun k => mark_turn K k
  have up := chances hK h.mean_small Φ
  rw [h.one, one_pow, mul_one] at up
  have low : 1 - η ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ ^ 2 := by
    have m := h.mixture hK (j := Classical.arbitrary ι) (B := 1) (by rw [one_mul, mul_one])
    have o : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    have e : (K : ℂ)⁻¹ * ∑ k : Fin K, ⟪ask (mean b) K (mark K ^ (k : ℕ)) Φ, (1 : V →L[ℂ] V) (ask (mean b) K (mark K ^ (k : ℕ)) Φ)⟫_ℂ - ⟪Φ, (1 : V →L[ℂ] V) Φ⟫_ℂ = (((K : ℝ)⁻¹ * ∑ k : Fin K, ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ ^ 2 - 1 : ℝ) : ℂ) := by
      simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, h.one]
      push_cast
      ring_nf
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at m
    have := (abs_le.mp (m.trans (mul_le_of_le_one_right nn o))).1
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra hh
    push_neg at hh
    have each : ∀ k : Fin K, ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ ^ 2 < 1 - η := fun k => by
      have a := h.alike round hK x (2 * Real.pi * (k : ℕ) / K)
      rw [← mk, ← hn] at a
      have l : ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ < 1 - η := by linarith
      have := norm_nonneg (ask (mean b) K (mark K ^ (k : ℕ)) Φ)
      nlinarith
    have s := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin K))) Finset.univ_nonempty fun k _ => each k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have := (inv_mul_lt_iff₀ r0).mpr s
    linarith
  · by_contra hh
    push_neg at hh
    have each : ∀ k : Fin K, 1 < ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ ^ 2 := fun k => by
      have a := h.alike round hK (2 * Real.pi * (k : ℕ) / K) x
      rw [← mk, ← hn] at a
      have l : 1 < ‖ask (mean b) K (mark K ^ (k : ℕ)) Φ‖ := by linarith
      nlinarith
    have s := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin K))) Finset.univ_nonempty fun k _ => each k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at s
    linarith

omit h in
/-- **The state at the time `t`**: what the state `Φ` becomes when the clocks are asked whether they show the time `t`, brought back to the length one. -/
noncomputable def told (b : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (ω : ℝ) (t : ℝ) : V := ((‖ask (mean b) K (turn (ω * t)) Φ‖⁻¹ : ℝ) : ℂ) • ask (mean b) K (turn (ω * t)) Φ

/-- **A history comes out, also with real clocks.** The clocks agree in the state `Φ` up to `δ`. The law leaves the whole unchanged up to `ρ`, and it turns the hands up to `γ`. Let `K` be a number of moments with `f = (K - 1) δ + ε + 2 drift K ρ γ ≤ 1 / 2`, where `drift K ρ γ = √K (ρ + (K - 1) γ / 2)`. Then the states `told b Φ K ω t`, made from `Φ` with the clocks alone, are a history:

* **It has the law**: what the law makes in the time `s` of the state at the time `t` is the state at the time `t + s`, up to `4 drift K ρ γ` in length.
* **Every clock shows the time in it**, up to `2 (√K δ + 2 / √K)`.
* **The state `Φ` is the even mixture of this history** for everything that leaves at least one clock alone, up to `4 f ‖B‖`. -/
theorem Loose.history [Nonempty ι] (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (fits : (K - 1) * δ + ε + 2 * drift K ρ γ ≤ 1 / 2) :
    (∀ s t, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s (told b Φ K ω t) - p • told b Φ K ω (t + s)‖ ≤ 4 * drift K ρ γ) ∧
    (∀ i, Clock (fun _ => b i) (told b Φ K ω) T ω (2 * (√K * δ + 2 / √K))) ∧
    ∀ (j : ι) (B : V →L[ℂ] V), B * b j = b j * B → ‖(given T (told b Φ K ω) 1 fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 4 * ((K - 1) * δ + ε + 2 * drift K ρ γ) * ‖B‖ := by
  set d := drift K ρ γ with hd
  set η := (K - 1 : ℝ) * δ + ε with hη
  have ρ0 : 0 ≤ ρ := by
    obtain ⟨p, _, hp⟩ := h.rest 0 le_rfl Fact.out
    exact (norm_nonneg _).trans hp
  have γ0 : 0 ≤ γ := (norm_nonneg _).trans (h.ticks 0 le_rfl Fact.out (Classical.arbitrary ι) 0 (Nat.pos_of_ne_zero hK))
  have d0 : 0 ≤ d := by
    have k1 : (0 : ℝ) ≤ K - 1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK)
    rw [hd, drift]
    positivity
  have η0 : 0 ≤ η := by
    have := h.pos'
    have := h.pos
    have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    have := mul_nonneg (sub_nonneg.mpr k1) ‹0 ≤ δ›
    linarith
  set n : ℝ → ℝ := fun t => ‖ask (mean b) K (turn (ω * t)) Φ‖ with hn
  have w : ∀ t, |n t - 1| ≤ η + d := fun t => h.weight round hK (by linarith) (ω * t)
  have nl : ∀ t, 1 / 2 ≤ n t := fun t => by linarith [(abs_le.mp (w t)).1]
  have n0 : ∀ t, 0 < n t := fun t => by linarith [nl t]
  have ni : ∀ t, (n t)⁻¹ ≤ 2 := fun t => by
    rw [inv_le_comm₀ (n0 t) two_pos]
    linarith [nl t]
  have nn : ∀ t, ‖(((n t)⁻¹ : ℝ) : ℂ)‖ = (n t)⁻¹ := fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (n0 t).le)]
  refine ⟨fun s t s0 sT => ?_, fun i => ⟨fun t _ _ => ?_, fun _ _ _ => h.small i, fun t _ _ => ?_, h.runs, round⟩, fun j B apart => ?_⟩
  · obtain ⟨p, p1, hp⟩ := h.moves hK s0 sT
    refine ⟨p, p1, ?_⟩
    have a := hp (turn (ω * t)) (turn_norm _)
    rw [← Anyhow.turn_split] at a
    set x := ask (mean b) K (turn (ω * t)) Φ with hx
    set y := ask (mean b) K (turn (ω * (t + s))) Φ with hy
    have nx : n t = ‖x‖ := rfl
    have ny : n (t + s) = ‖y‖ := rfl
    have xy : |‖y‖ - ‖x‖| ≤ d := by
      have := abs_norm_sub_norm_le (U s x) (p • y)
      rw [LinearIsometryEquiv.norm_map, norm_smul, p1, one_mul, abs_sub_comm] at this
      exact this.trans a
    have e : U s (told b Φ K ω t) - p • told b Φ K ω (t + s) = (((n t)⁻¹ : ℝ) : ℂ) • (U s x - p • y) + (((n t)⁻¹ - (n (t + s))⁻¹ : ℝ) : ℂ) • p • y := by
      rw [told, told, map_smul, smul_comm p]
      push_cast
      module
    have q : |(n t)⁻¹ - (n (t + s))⁻¹| * ‖y‖ ≤ 2 * d := by
      have : (n t)⁻¹ - (n (t + s))⁻¹ = (n t)⁻¹ * (n (t + s))⁻¹ * (‖y‖ - ‖x‖) := by
        rw [← nx, ← ny]
        field_simp [(n0 t).ne', (n0 (t + s)).ne']
      rw [this, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (n0 t)), abs_of_pos (inv_pos.mpr (n0 (t + s))), ← ny]
      calc (n t)⁻¹ * (n (t + s))⁻¹ * |n (t + s) - ‖x‖| * n (t + s) = (n t)⁻¹ * |n (t + s) - ‖x‖| * ((n (t + s))⁻¹ * n (t + s)) := by ring
        _ = (n t)⁻¹ * |n (t + s) - ‖x‖| := by rw [inv_mul_cancel₀ (n0 (t + s)).ne', mul_one]
        _ ≤ 2 * d := mul_le_mul (ni t) xy (abs_nonneg _) zero_le_two
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, nn, norm_smul, norm_smul, p1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (ni t) a (norm_nonneg _) zero_le_two
    linarith
  · rw [told, norm_smul, nn t]
    exact inv_mul_cancel₀ (n0 t).ne'
  · have e : b i (told b Φ K ω t) - turn (ω * t) • told b Φ K ω t = (((n t)⁻¹ : ℝ) : ℂ) • (b i (ask (mean b) K (turn (ω * t)) Φ) - turn (ω * t) • ask (mean b) K (turn (ω * t)) Φ) := by
      rw [told, map_smul, smul_sub, smul_comm (turn (ω * t))]
    rw [e, norm_smul, nn]
    exact mul_le_mul (ni t) (h.shown (turn_norm (ω * t)) i) (norm_nonneg _) zero_le_two
  · have hf : Held fun g : AddCircle T => ask (mean b) K (turn (ω * Anyhow.when g)) Φ := ⟨_, fun g => (ask (mean b) K _).le_of_opNorm_le (ask_small h.mean_small K (turn_norm _)) Φ⟩
    have l1 : Limited fun g : AddCircle T => ⟪ask (mean b) K (turn (ω * Anyhow.when g)) Φ, B (ask (mean b) K (turn (ω * Anyhow.when g)) Φ)⟫_ℂ := hf.inner (by simpa using (held_const (G := AddCircle T) B).pushed hf 0)
    set F : AddCircle T → ℂ := fun g => ⟪ask (mean b) K (turn (ω * Anyhow.when g)) Φ, B (ask (mean b) K (turn (ω * Anyhow.when g)) Φ)⟫_ℂ with hF
    have Fb : ∀ g, ‖F g‖ ≤ n (Anyhow.when g) ^ 2 * ‖B‖ := fun g => by
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ n (Anyhow.when g) * (‖B‖ * n (Anyhow.when g)) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (n0 _).le
        _ = _ := by ring
    have l2 : ∀ g, ‖((((n (Anyhow.when g))⁻¹ : ℝ) : ℂ) ^ 2 - 1) * F g‖ ≤ (η + d) * (2 + (η + d)) * ‖B‖ := fun g => by
      set m := n (Anyhow.when g) with hm
      have m0 : 0 < m := n0 _
      have mw : |m - 1| ≤ η + d := w _
      have c : ‖(((m⁻¹ : ℝ) : ℂ) ^ 2 - 1)‖ * m ^ 2 = |1 - m ^ 2| := by
        have : ((m⁻¹ : ℝ) : ℂ) ^ 2 - 1 = ((m⁻¹ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos (pow_pos m0 2), ← abs_mul, abs_of_pos (pow_pos m0 2)]
        congr 1
        field_simp
      rw [norm_mul]
      calc _ ≤ ‖(((m⁻¹ : ℝ) : ℂ) ^ 2 - 1)‖ * (m ^ 2 * ‖B‖) := mul_le_mul_of_nonneg_left (Fb g) (norm_nonneg _)
        _ = |1 - m ^ 2| * ‖B‖ := by rw [← c]; ring
        _ ≤ (η + d) * (2 + (η + d)) * ‖B‖ := by
          gcongr
          rw [show 1 - m ^ 2 = (1 - m) * (1 + m) by ring, abs_mul, abs_sub_comm]
          have : |1 + m| ≤ 2 + (η + d) := by rw [abs_of_pos (by linarith)]; linarith [(abs_le.mp mw).2]
          gcongr
    have g1 : (given T (told b Φ K ω) 1 fun _ => B) = overall F + overall fun g => ((((n (Anyhow.when g))⁻¹ : ℝ) : ℂ) ^ 2 - 1) * F g := by
      rw [← overall_add l1 ⟨_, l2⟩]
      refine congrArg overall (funext fun g => ?_)
      simp only [Pi.one_apply, ContinuousLinearMap.one_apply, told]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    have g2 : overall F = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ⟪(mean b ^ l) Φ, B ((mean b ^ l) Φ)⟫_ℂ := dialled h.mean_small h.runs round hK B Φ
    have lv := h.level hK apart
    rw [← g2, ← hη] at lv
    have o := overall_le l2
    have t := norm_add_le (overall F - ⟪Φ, B Φ⟫_ℂ) (overall fun g => ((((n (Anyhow.when g))⁻¹ : ℝ) : ℂ) ^ 2 - 1) * F g)
    rw [g1, show ∀ x y q : ℂ, x + y - q = x - q + y from fun x y q => by ring]
    have fin : η * ‖B‖ + (η + d) * (2 + (η + d)) * ‖B‖ ≤ 4 * (η + 2 * d) * ‖B‖ := by
      rw [← add_mul]
      gcongr
      nlinarith
    linarith

omit h in
/-- The same with one error `γ` for both. -/
theorem Loose.history_same [Nonempty ι] (h : Loose U b Φ K T ω γ γ δ ε) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (fits : (K - 1) * δ + ε + √K * ((K + 1) * γ) ≤ 1 / 2) :
    (∀ s t, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s (told b Φ K ω t) - p • told b Φ K ω (t + s)‖ ≤ 2 * (√K * ((K + 1) * γ))) ∧
    (∀ i, Clock (fun _ => b i) (told b Φ K ω) T ω (2 * (√K * δ + 2 / √K))) ∧
    ∀ (j : ι) (B : V →L[ℂ] V), B * b j = b j * B → ‖(given T (told b Φ K ω) 1 fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 4 * ((K - 1) * δ + ε + √K * ((K + 1) * γ)) * ‖B‖ := by
  have e : √(K : ℝ) * ((K + 1) * γ) = 2 * drift K γ γ := by rw [drift_same]; ring
  rw [e, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  exact h.history round hK (by rwa [e] at fits)

end circle

end loose

#print axioms even
#print axioms drift_same
#print axioms turn_back
#print axioms Loose.mean_ticks
#print axioms Loose.follow
#print axioms Loose.moves
#print axioms Loose.alike
#print axioms Loose.weight
#print axioms Loose.history
#print axioms Loose.history_same
end Loosely
