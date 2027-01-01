import Clockticks

/- **A clock whose steps fit the marks.**

`Clockticks.ticks` finds a good rate of the clock and then lets the number of levels be any large number. Here the rate and the number of levels are chosen together, so that the marks `i σ` at which one asks are among the `m` marks that the clock tells apart completely.

**What is proved.**
* `rate q σ = 2 π / (q σ)`: the clock comes back to the same mark after `q` steps of the length `σ`. With `m = q p` levels the smallest step of the clock is `σ / p`, and the mark `i σ` is the mark number `i p` (`mark_is`).
* `apart`: two different marks of the `m` marks have nothing in common. `frame`: a state of clock and rest is the same as a list of `m` states of the rest, one for each mark, and the lengths agree.
* `even_sharp`: for every error the clock with `q = 16 N` and large `p` is as sharp as `Clockticks` needs.
* `sharp_ticks`: `Clockticks.ticks` with any clock that is sharp enough, so also with this one. The proof is the one of `Clockticks.ticks`.

**What this does not show.** Nothing new about time. All limits of `Clockticks` stay. -/
namespace Evenclock
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks
open Samemark (Sharp)
open Fieldenergy (join)
open OneTime (turn_add turn_norm)

universe u
variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-! ### The marks of a clock -/

/-- The mark number `j` of a clock with `m` levels. Two neighbours differ by the smallest step that the clock tells apart completely. -/
noncomputable def mark (m : ℕ) (ω : ℝ) (j : ℤ) : ℝ := 2 * Real.pi * j / (m * ω)

/-- The clock shows `s`, and the rest is `y`. This is the clock that was set to zero, after the time `s`. -/
noncomputable def showing (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (m : ℕ) (ω s : ℝ) : Y →L[ℂ] Both m Y := jointly m (fun _ => ContinuousLinearMap.id ℂ Y) ω s ∘L set m

theorem showing_at (s : ℝ) (y : Y) (k : Fin m) : showing Y m ω s y k = OneTime.turn (-(ω * (k : ℕ) * s)) • ((1 / √m : ℝ) : ℂ) • y := rfl

/-- At the mark zero this is the clock that is set. -/
theorem showing_zero (y : Y) : showing Y m ω 0 y = set m y := by
  rw [showing, jointly_zero rfl]; rfl

/-- Asked at the mark `s`, a clock that shows `t` answers with its overlap. -/
theorem hand_showing (s t : ℝ) (y : Y) : hand Y m ω s (showing Y m ω t y) = shown m ω (s - t) • y := by
  have r : ((1 / √m : ℝ) : ℂ) * ((1 / √m : ℝ) : ℂ) = 1 / m := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    push_cast
    ring
  rw [hand_at, shown, Finset.sum_div, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : OneTime.turn (ω * (k : ℕ) * (s - t)) = OneTime.turn (ω * (k : ℕ) * s) * OneTime.turn (-(ω * (k : ℕ) * t)) := by
    rw [← turn_add]; congr 1; ring
  rw [showing_at, smul_smul, smul_smul, smul_smul, e, div_eq_mul_one_div (_ * _) (m : ℂ), ← r]
  congr 1
  ring

/-- A full turn of the clock. -/
theorem turn_full (l : ℤ) : OneTime.turn (2 * Real.pi * l) = 1 := by
  rw [OneTime.turn, Complex.exp_eq_one_iff]
  exact ⟨l, by push_cast; ring⟩

/-- A mark counts only up to full turns of the clock. -/
theorem hand_round (m0 : m ≠ 0) (ω0 : ω ≠ 0) (j l : ℤ) : hand Y m ω (mark m ω (j + m * l)) = hand Y m ω (mark m ω j) := by
  have m0' : (m : ℝ) ≠ 0 := by exact_mod_cast m0
  refine ContinuousLinearMap.ext fun w => ?_
  rw [hand_at, hand_at]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ω * (k : ℕ) * mark m ω (j + m * l) = ω * (k : ℕ) * mark m ω j + 2 * Real.pi * ((k : ℕ) * l : ℤ) := by
    rw [mark, mark]; push_cast; field_simp
  rw [e, turn_add, turn_full, one_mul]

/-- The same for the clock that shows a mark. -/
theorem showing_round (m0 : m ≠ 0) (ω0 : ω ≠ 0) (j l : ℤ) : showing Y m ω (mark m ω (j + m * l)) = showing Y m ω (mark m ω j) := by
  have m0' : (m : ℝ) ≠ 0 := by exact_mod_cast m0
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun k => ?_
  rw [showing_at, showing_at]
  have e : -(ω * (k : ℕ) * mark m ω (j + m * l)) = -(ω * (k : ℕ) * mark m ω j) + 2 * Real.pi * (-((k : ℕ) * l) : ℤ) := by
    rw [mark, mark]; push_cast; field_simp; ring
  rw [e, turn_add, turn_full, one_mul]

/-- **Two different marks have nothing in common.** -/
theorem apart (m0 : m ≠ 0) (ω0 : ω ≠ 0) (i j : Fin m) : shown m ω (mark m ω (i : ℕ) - mark m ω (j : ℕ)) = if i = j then 1 else 0 := by
  have m0' : (m : ℂ) ≠ 0 := by exact_mod_cast m0
  have ω0' : (ω : ℂ) ≠ 0 := by exact_mod_cast ω0
  have e : ∀ k : Fin m, OneTime.turn (ω * (k : ℕ) * (mark m ω (i : ℕ) - mark m ω (j : ℕ))) = (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / m) ^ ((j : ℕ) * (k : ℕ))) * Complex.exp (2 * Real.pi * Complex.I / m) ^ ((i : ℕ) * (k : ℕ)) := fun k => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add, OneTime.turn]
    congr 1
    simp only [mark, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    push_cast
    field_simp
    ring
  rw [shown, Finset.sum_congr rfl fun k _ => e k, round m0 j i]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, div_self m0']
  · rw [if_neg h, if_neg fun h' => h h'.symm, zero_div]

/-- What the state says about the rest at each of the `m` marks. -/
noncomputable def list (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) : Both m Y →ₗᵢ[ℂ] Both m Y where
  toFun w := WithLp.toLp 2 fun j : Fin m => hand Y m ω (mark m ω (j : ℕ)) w
  map_add' v w := PiLp.ext fun j => map_add _ v w
  map_smul' c w := PiLp.ext fun j => map_smul _ c w
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, ← marks m0 ω0 0 w]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mark]

theorem list_at (m0 : m ≠ 0) (ω0 : ω ≠ 0) (w : Both m Y) (j : Fin m) : list Y m0 ω0 w j = hand Y m ω (mark m ω (j : ℕ)) w := rfl

/-- **Every list of answers belongs to a state.** -/
theorem list_onto (m0 : m ≠ 0) (ω0 : ω ≠ 0) : Surjective (list Y m0 ω0) := fun u => by
  refine ⟨∑ j : Fin m, showing Y m ω (mark m ω (j : ℕ)) (u j), PiLp.ext fun i => ?_⟩
  rw [list_at, map_sum]
  simp only [hand_showing, apart m0 ω0, ite_smul, one_smul, zero_smul]
  simp

/-- **A state of clock and rest is a list of states of the rest**, one for each mark. -/
noncomputable def frame (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) : Both m Y ≃ₗᵢ[ℂ] Both m Y := LinearIsometryEquiv.ofSurjective (list Y m0 ω0) (list_onto m0 ω0)

theorem frame_at (m0 : m ≠ 0) (ω0 : ω ≠ 0) (w : Both m Y) (j : Fin m) : frame Y m0 ω0 w j = hand Y m ω (mark m ω (j : ℕ)) w := rfl

/-- Two states that say the same at each mark are the same. -/
theorem frame_ext (m0 : m ≠ 0) (ω0 : ω ≠ 0) {v w : Both m Y} (h : ∀ j : Fin m, hand Y m ω (mark m ω (j : ℕ)) v = hand Y m ω (mark m ω (j : ℕ)) w) : v = w := (frame Y m0 ω0).injective (PiLp.ext h)

/-! ### The clock whose marks are the steps -/

/-- The rate of a clock that comes back to the same mark after `q` steps of the length `σ`. -/
noncomputable def rate (q : ℕ) (σ : ℝ) : ℝ := 2 * Real.pi / (q * σ)

theorem rate_pos {q : ℕ} (q0 : 0 < q) {σ : ℝ} (σ0 : 0 < σ) : 0 < rate q σ := by
  have : (0 : ℝ) < q := by exact_mod_cast q0
  have := Real.pi_pos
  rw [rate]; positivity

/-- **The mark `i σ` is the mark number `i p`** of the clock with `q p` levels. -/
theorem mark_is {q p : ℕ} (q0 : 0 < q) (p0 : 0 < p) {σ : ℝ} (σ0 : 0 < σ) (i : ℤ) : mark (q * p) (rate q σ) (i * p) = i * σ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q0
  have hp : (0 : ℝ) < p := by exact_mod_cast p0
  have := Real.pi_pos
  rw [mark, rate]
  push_cast
  field_simp

/-- **A clock of this kind is as sharp as one wants**: `16 N` steps in one turn, and enough levels for each step. -/
theorem even_sharp {σ κ : ℝ} (σ0 : 0 < σ) (κ0 : 0 < κ) {N : ℕ} (N0 : 0 < N) : ∃ p₁ : ℕ, 0 < p₁ ∧ ∀ p ≥ p₁, Sharp (16 * N * p) (rate (16 * N) σ) σ κ (2 * N) := by
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge (1 / κ)
  refine ⟨p₀ + 1, p₀.succ_pos, fun p hp u h₁ h₂ => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast N0
  have pi := Real.pi_pos
  have p1 : 1 / κ ≤ p := hp₀.trans (by exact_mod_cast (Nat.le_succ _).trans hp)
  have pp : (0 : ℝ) < p := by exact_mod_cast p₀.succ_pos.trans_le hp
  have size : |rate (16 * N) σ * u| = 2 * Real.pi / (16 * N) * (|u| / σ) := by
    rw [abs_mul, abs_of_pos (rate_pos (by omega) σ0), rate]; push_cast; field_simp
  have a : 1 ≤ |u| / σ := (one_le_div₀ σ0).mpr h₁
  have b : |u| / σ ≤ 2 * N := (div_le_iff₀ σ0).mpr (by exact_mod_cast h₂)
  have small : |rate (16 * N) σ * u| ≤ 1 := by
    rw [size]
    calc _ ≤ 2 * Real.pi / (16 * N) * (2 * N) := by gcongr
      _ = 4 * Real.pi / 16 := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; linarith [Real.pi_le_four]
  have far : 4 / (16 * N) ≤ ‖OneTime.turn (rate (16 * N) σ * u) - 1‖ := by
    refine le_trans ?_ (turn_far small)
    rw [size]
    calc (4 : ℝ) / (16 * N) = 2 / Real.pi * (2 * Real.pi / (16 * N) * 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  have ne : OneTime.turn (rate (16 * N) σ * u) ≠ 1 := fun h => by
    rw [h, sub_self, norm_zero] at far
    exact absurd far (not_le.mpr (by positivity))
  refine (shown_small _ ne).trans ?_
  have mp : (0 : ℝ) < (16 * N * p : ℕ) := by push_cast; positivity
  calc _ ≤ 2 / (((16 * N * p : ℕ) : ℝ) * (4 / (16 * N))) := by gcongr
    _ = 1 / 2 * (1 / p) := by push_cast; field_simp; ring
    _ ≤ 1 / 2 * κ := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rwa [one_div_le pp κ0]
    _ ≤ κ := by linarith

/-! ### `Clockticks.ticks` for any sharp clock -/

variable {n : ℕ} [CompleteSpace Y]

/-- **`Clockticks.ticks` with the clock left free.** For every number `N` of steps, every length `σ` of a step and every error `e` there is a number `κ` so that everything in `Clockticks.ticks` is right for every clock that is sharp up to `κ`. -/
theorem sharp_ticks {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ N : ℕ, 0 < N → ∀ σ : ℝ, 0 < σ → N * σ ≤ t₀ → ∀ e : ℝ, 0 < e → ∃ κ, 0 < κ ∧ ∀ (m : ℕ) (ω : ℝ), 0 < m → 0 < ω → Sharp m ω σ κ (2 * N) →
      ∀ (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → τ ≤ σ → ∃ q p M c A q' p' M' c' A', ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬∃ X y₀ Q₀ i j, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X y₀ Q₀ i j) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (X : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ),
            (∀ x ∈ G, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) (X x) (y₀ x) (Q₀ x) (i x) (j x)) ∧
            ∀ F ⊆ G, ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N,
              (1 - e) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ∑ x ∈ F, all_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (X x) σ N (i₀ * σ) ∧
              ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |∑ x ∈ F, all_asked (hand Y m ω) B (X x) σ N (i₀ * σ) - ∑ x ∈ F, (⟪(own g self).go (i₀ * σ) (y₀ x), B ((own g self).go (i₀ * σ) (y₀ x))⟫_ℂ).re| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  have low' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => low q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have rate' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => rate q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have sV : ContDiff ℝ (0 + 3 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have hₐ : a₀ ∈ Icc α₁ β₁ := ⟨a₂.le.trans h₀.1.le, h₀.2.le.trans b₂.le⟩
  obtain ⟨R, c₀, R0', c0, H⟩ := Nearclock.clock_both sU sQ U0 Q0 D0 L0 Λ0 bend a₁ a₂ h₀ b₂ b₁ R0 hr sS sy sy₁ some even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun N N0 σ σ0 hN e e0 => ?_⟩
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  obtain ⟨κ, κ0, κ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 14 * N * κ ≤ e := by
    refine ⟨min (1 / 4) (e / (14 * N)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have := min_le_right (1 / 4) (e / (14 * N))
    rwa [le_div_iff₀' (by positivity)] at this
  have hκ' := (small_error N0 κ0 κ1 hκ).2
  refine ⟨κ, κ0, fun m ω mp ω0 sharp g self => ?_⟩
  obtain ⟨d₀, d0', H⟩ := H m mp.ne' ω ω0.ne' g self κ κ0
  have slow := slowest_pos few
  refine ⟨min d₀ (e * σ * slowest α₁ β₁ _ δ), lt_min d0' (by positivity), fun d d0 hd τ τ0 hτ => ?_⟩
  have hd' := (div_le_iff₀ slow).mpr (hd.trans (min_le_right _ _))
  obtain ⟨q, p, M, c, A, q', p', M', c', A', H⟩ := H d d0 (hd.trans (min_le_left _ _)) τ τ0
  obtain ⟨K₀, K1, H⟩ := H κ κ0
  refine ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st, one, there, H⟩ := H K hK
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, one, there, fun s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest, X, y₀, Q₀, i, j, said⟩ := H s₀ k₀
  have near : ∀ x : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ), spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) → |spot K s₀ x.1 0 - a₀| ≤ d := fun x hx => within hx.1
  refine ⟨G, hG, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun good => (hF x hx).2 ?_⟩, X, y₀, Q₀, i, j, fun x hx => tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hG x hx)) (said x hx), fun F hF i₀ hi₀ => ?_⟩
  · obtain ⟨X, y₀, Q₀, i, j, said⟩ := reads mp.ne' ω0.ne' self sV v0 low' rate' few τ0.le good.1 good.2
    exact ⟨X, y₀, Q₀, i, j, tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hF x hx).1) said⟩
  · have each := fun x hx => one_start self mp N0 σ0 κ0 κ1 hκ hN hτ sharp (said x (hF hx)) hi₀
    refine ⟨?_, fun B B1 => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx => (each x hx).1
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => (each x hx).2 B B1)

#print axioms showing_at
#print axioms showing_zero
#print axioms hand_showing
#print axioms turn_full
#print axioms hand_round
#print axioms showing_round
#print axioms apart
#print axioms list_at
#print axioms list_onto
#print axioms frame_at
#print axioms frame_ext
#print axioms rate_pos
#print axioms mark_is
#print axioms even_sharp
#print axioms sharp_ticks
end Evenclock
