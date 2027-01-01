import Statecarried

/- **What happens to the matter step by step, in a state without time.**

A universe has one size and `n` fields. Its state obeys the equation without time and nothing else. Beside any matter `Y` stands a clock that acts on it: at the mark `i σ` of the clock the unitary step `W i` is done to the matter. The steps are free. `Clockticks.ticks` has only the matter's own movement, and its clock does nothing.

**What is proved.** `steps`. At the size `a₀` of space the clock shows zero beside the matter. Take any number `N` of steps of any length `σ` that fit into the time `t₀`, any error `e` and any sequence of unitary steps `W i`. Then there is a clock, and a bounded self-adjoint energy of clock and matter together (`Clockacts.energy`), for which the following is right. Exactly one state has this start. Nearly all of what it says near the size `a₀` comes from starts through which a whole history of the universe goes, on which the clock shows the step (`Follows`). Ask about the matter under the condition that the clock shows the mark `i₀ σ`, and add up the answers of all these histories at the moments `k σ` with `|k| < N`, without naming one. The result is that of the matter at the start, after the steps `W 1`, `W 2`, …, `W i₀`, done in this order. Before the size `a₀` the steps `W 0`, `W (-1)`, … are undone. They can be taken as the identity. The clock shows each mark with nearly the whole weight.
The energy depends on `N`, `h`, `σ` and the steps, and not on `K` or on the state. The thickness of the slab, the packets and `K₀` do not depend on the steps.
The proof takes the one state of `Clockticks.ticks` with a clock that does nothing beside matter without energy, and moves it by one unitary of clock and matter that is the same at all places.

**What this does not show.** The energy is made for this purpose and is not the one of a known clock. The clock is ideal, and it is not disturbed by what it does. Clock and steps are put in, and so are the packets with which the state is asked. Steps are done at the marks; that the matter changes smoothly between them is not shown. Each history is asked with packets that belong to one moment each. All limits of `Clockticks` stay: more steps are shorter steps, `K₀` depends on the clock and on `e`, nothing is said about starts far from the size `a₀`, and "nearly all" has the sense given there. -/
namespace Drivensteps
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks Evenclock Clockacts Statecarried
open Samemark (first)
open Fieldenergy (join)

universe u
variable {n : ℕ} {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-- **The start `z` is followed by a clock that acts**, up to the error `e`, with `N` steps of the length `σ`. `H` is the energy of clock and rest together, and `J i` is what has happened to the rest up to the step `i`. `Q₀` is a whole history of the universe through `z`, as in `Clockticks.Tells`, and `X s` is what the state says at the moment `s` of this history.
1. The state is followed for at least `N - 1` steps before and after the moment zero.
2. At the moment zero the clock is set to zero, beside the rest `first Y m ω X`. This is the rest at the start, under the condition that the clock shows zero there.
3. At each step `i₀` the clock shows the mark `i₀ σ`. At each moment `s` the rest, under the condition that the clock shows the mark `i₀ σ`, is the rest at the start moved by `J i₀`, times the number `shown m ω (i₀ σ - s)`.
4. Space has the size `a₀` at exactly one moment of the history, and this moment is at most the part `e` of one step away from zero. -/
def Follows (V : (Fin (n + 1) → ℝ) → ℝ) (H : Both m Y →L[ℂ] Both m Y) (J : ℤ → Y ≃ₗᵢ[ℂ] Y) (ω α₁ β₁ a₀ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R e σ : ℝ) (N : ℕ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → Both m Y) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (X : ℝ → Both m Y) (Q₀ : ℝ → Fin (n + 1) → ℝ) (i j : ℕ) : Prop :=
  Across V H α₁ β₁ t₀ τ δ q q' z i j Q₀ ∧ ((N : ℝ) - 1) * σ ≤ i * τ ∧ ((N : ℝ) - 1) * σ ≤ j * τ ∧
  (∀ s ∈ Icc 0 (j * τ), X s = answer K R (q j) (p j) (M j) (c j) (A j) Ψ z s) ∧ (∀ s ∈ Icc 0 (i * τ), X (-s) = answer K R (q' i) (p' i) (M' i) (c' i) (A' i) Ψ z s) ∧
  ‖X 0‖ ^ 2 = heft K R M₀ Ψ z ∧ ‖X 0 - set m (first Y m ω X)‖ ≤ e * ‖X 0‖ ∧
  (∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N, (1 - e) * ‖X 0‖ ≤ ‖hand Y m ω (i₀ * σ) (X (i₀ * σ))‖ ∧
    ∀ s ∈ Icc (-(i * τ)) (j * τ), ‖hand Y m ω (i₀ * σ) (X s) - shown m ω (i₀ * σ - s) • J i₀ (first Y m ω X)‖ ≤ e * ‖X 0‖ ∧ ‖hand Y m ω (i₀ * σ) (X s)‖ ≤ (‖shown m ω (i₀ * σ - s)‖ + e) * ‖X 0‖) ∧
  ∃ u t P₀, Crosses V (content fun _ => H) proper α₁ β₁ u t z Q₀ P₀ ∧ i * τ ≤ u ∧ j * τ ≤ t ∧ ∃ s₀ ∈ Icc (-u) t, |s₀| ≤ e * σ ∧ Q₀ s₀ 0 = a₀ ∧ ∀ s ∈ Icc (-u) t, Q₀ s 0 = a₀ → s = s₀

variable [CompleteSpace Y]

/-- **A start that tells the time of a clock that does nothing is followed by the clock that acts.** `T` is a unitary that does `J i₀` to the rest if the clock shows the mark `i₀ σ`. -/
theorem follows (m0 : 0 < m) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪(0 : Y →L[ℂ] Y) u, v⟫_ℂ = ⟪u, (0 : Y →L[ℂ] Y) v⟫_ℂ) {V : (Fin (n + 1) → ℝ) → ℝ} (H : Both m Y →L[ℂ] Both m Y) {J : ℤ → Y ≃ₗᵢ[ℂ] Y} (T : Both m Y ≃ₗᵢ[ℂ] Both m Y) {α₁ β₁ a₀ t₀ δ τ R κ e σ : ℝ} {N : ℕ} (N0 : 0 < N) (σ0 : 0 < σ) (κ0 : 0 < κ) (hκ : 2 * κ ≤ e)
    (now : ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N, ∀ w, hand Y m ω (i₀ * σ) (T w) = J i₀ (hand Y m ω (i₀ * σ) w)) (still : ∀ y, T (set m y) = set m y) (J0 : ∀ y, J 0 y = y)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {X : ℝ → Both m Y} {y₀ : Y} {Q₀ : ℝ → Fin (n + 1) → ℝ} {i j : ℕ}
    (t : Tells V 0 self m ω α₁ β₁ a₀ t₀ M₀ δ τ R κ σ N q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j) : Follows V H J ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K (fun q => T (Ψ q)) z (fun s => T (X s)) Q₀ i j := by
  obtain ⟨a, l₁, l₂, x₁, x₂, w, f, r, u, t, P₀, y, hu, ht, s₀, hs₀, le, e₀, one⟩ := t
  have up : ∀ {x y : ℝ}, x ≤ y → x * ‖X 0‖ ≤ y * ‖X 0‖ := fun h => mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have z0 : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) N := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have same : first Y m ω (fun s => T (X s)) = first Y m ω X := by
    have h := now 0 z0 (X 0)
    rw [Int.cast_zero, zero_mul, J0] at h
    exact h
  have near := (first_near (ω := ω) m0 ω0 f).1
  refine ⟨across_any H a, l₁, l₂, fun s hs => ?_, fun s hs => ?_, ?_, ?_, fun i₀ h₀ => ⟨?_, fun s hs => ⟨?_, ?_⟩⟩, u, t, P₀, crosses_any _ y, hu, ht, s₀, hs₀, le.trans (mul_le_mul_of_nonneg_right (by linarith) σ0.le), e₀, one⟩
  · show T (X s) = _
    rw [x₁ s hs]
    exact (told_carried T K R _ _ _ _ _ Ψ s).symm
  · show T (X (-s)) = _
    rw [x₂ s hs]
    exact (told_carried T K R _ _ _ _ _ Ψ s).symm
  · rw [heft_carried, T.norm_map, w]
  · rw [same, ← still (first Y m ω X), ← map_sub, T.norm_map, T.norm_map]
    have e : X 0 - set m (first Y m ω X) = (X 0 - set m y₀) + set m (y₀ - first Y m ω X) := by rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [set_norm m0]
    refine (add_le_add f near).trans ?_
    rw [← add_mul]
    exact up (by linarith)
  · rw [T.norm_map, now i₀ h₀, LinearIsometryEquiv.norm_map]
    exact (up (by linarith)).trans (r _ (inside σ0 l₁ l₂ h₀)).1
  · rw [T.norm_map, now i₀ h₀, same, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    have h := ((r s hs).2 (i₀ * σ)).1
    rw [own_rest] at h
    have e : hand Y m ω (i₀ * σ) (X s) - shown m ω (i₀ * σ - s) • first Y m ω X = (hand Y m ω (i₀ * σ) (X s) - shown m ω (i₀ * σ - s) • y₀) + shown m ω (i₀ * σ - s) • (y₀ - first Y m ω X) := by rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add h ((mul_le_of_le_one_left (norm_nonneg _) (shown_le m ω _)).trans near)).trans ?_
    rw [← add_mul]
    exact up (by linarith)
  · rw [T.norm_map, now i₀ h₀, LinearIsometryEquiv.norm_map]
    exact ((r s hs).2 (i₀ * σ)).2.trans (up (by linarith))

omit [CompleteSpace Y] in
/-- What one start answers, if `y₀` is replaced by the rest that is read from the clock at the start. -/
theorem first_answer (m0 : 0 < m) (ω0 : ω ≠ 0) {X : ℝ → Both m Y} {y₀ : Y} {κ : ℝ} (f : ‖X 0 - set m y₀‖ ≤ κ * ‖X 0‖) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) : |(⟪y₀, B y₀⟫_ℂ).re - (⟪first Y m ω X, B (first Y m ω X)⟫_ℂ).re| ≤ (κ * κ + 2 * κ) * ‖X 0‖ ^ 2 := by
  have h := first_near (ω := ω) m0 ω0 f
  exact (near_square B1 h.1 h.2).trans (le_of_eq (by ring))

omit [CompleteSpace Y] in
/-- The clock alone has the same energy whatever is done to the rest. -/
theorem joint_each (B : Y →L[ℂ] Y) (w : Both m Y) : joint m (0 : Y →L[ℂ] Y) ω (each (fun _ => B) w) = each (fun _ => B) (joint m (0 : Y →L[ℂ] Y) ω w) := PiLp.ext fun k => by
  show (0 : Y) + ((ω * (k : ℕ) : ℝ) : ℂ) • B (w k) = B ((0 : Y) + ((ω * (k : ℕ) : ℝ) : ℂ) • w k)
  rw [zero_add, zero_add, map_smul]

omit [CompleteSpace Y] in
/-- A question to the rest can be asked before or after the clock is read. -/
theorem hand_each (B : Y →L[ℂ] Y) (s : ℝ) (w : Both m Y) : hand Y m ω s (each (fun _ => B) w) = B (hand Y m ω s w) := by
  rw [hand_at, hand_at, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

omit [CompleteSpace Y] in
/-- And it can be asked before or after the clock is set. -/
theorem each_set (B : Y →L[ℂ] Y) (y : Y) : each (fun _ : Fin m => B) (set m y) = set m (B y) := PiLp.ext fun k => by
  rw [each_at, set_at, set_at, map_smul]

/-- A question is at most one large after a small error is shared out. -/
theorem shared {κ e : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1) (hκ : 4 * κ ≤ e) : κ + (κ * κ + 2 * κ) ≤ e := by nlinarith

/-- The marks between `-N` and `N` are far less than half a turn of the clock. -/
theorem half_turn {N : ℕ} {i₀ : ℤ} (h : i₀ ∈ Finset.Ioo (-(N : ℤ)) N) : 2 * |i₀| < (16 * N : ℕ) := by
  rw [Finset.mem_Ioo] at h
  have := abs_lt.mpr h
  push_cast
  omega

/-- The clock has `16 N` steps in one turn. -/
theorem turns {N : ℕ} (N0 : 0 < N) : 0 < 16 * N := by omega

/-- **A sequence of steps in a state without time.** The universe, its start at the size `a₀` and the order of the choices are those of `Clockticks.ticks`. The clock has `16 N` steps of the length `σ` in one turn and `h` levels for each step, where `h` is large enough for `N`, `σ` and `e`. `W i` is any sequence of unitary steps of the matter `Y`, and `done W i` is what has happened up to the step `i`.

For every slab of a thickness `d ≤ d₀`, every `τ ≤ σ`, every `K ≥ K₀` and every sequence `W` the energy of clock and matter together is self-adjoint, and exactly one state has the start "the clock shows zero beside `y`". Ask it at starts with sizes within `d` of `a₀`.
1. Finitely many starts `G` carry a fixed part of what the state says there, and each of them is followed by the clock (`Follows`).
2. Any finitely many starts there that are not followed have together at most the part `ε` of the weight of `G`.
3. What is true of the matter in the whole start is true of it at each start in `G`.
4. Take any of the starts in `G` together, and a mark `i₀ σ` with a whole number `i₀` between `-N` and `N`. The clock shows this mark with at least the part `1 - e` of the weight. Ask the matter with any `B` at this mark, and add up the answers of all histories at all moments `i σ`. The sum is what the matter at the starts answers after the steps up to `i₀`, up to the part `e` of the weight. -/
theorem steps {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ (N : ℕ) (N0 : 0 < N) (σ : ℝ) (σ0 : 0 < σ), N * σ ≤ t₀ → ∀ e : ℝ, 0 < e → ∃ h₁ : ℕ, ∀ (h : ℕ) (h0 : 0 < h), h₁ ≤ h → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → τ ≤ σ → ∃ q p M c A q' p' M' c' A', ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ W : ℤ → Y ≃ₗᵢ[ℂ] Y, (∀ u v, ⟪energy (turns N0) h0 σ0 (done W) u, v⟫_ℂ = ⟪u, energy (turns N0) h0 σ0 (done W) v⟫_ℂ) ∧
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => energy (turns N0) h0 σ0 (done W)) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set (16 * N * h) (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set (16 * N * h) (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => energy (turns N0) h0 σ0 (done W)) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬∃ X Q₀ i j, Follows (ours U Q D L k) (energy (turns N0) h0 σ0 (done W)) (done W) (rate (16 * N) σ) α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X Q₀ i j) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (X : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both (16 * N * h) Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ),
            (∀ x ∈ G, Follows (ours U Q D L k) (energy (turns N0) h0 σ0 (done W)) (done W) (rate (16 * N) σ) α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) (X x) (Q₀ x) (i x) (j x)) ∧
            (∀ B : Y →L[ℂ] Y, (∀ f, B (y f) = y f ∧ B (y₁ f) = y₁ f) → ∀ x ∈ G, B (first Y (16 * N * h) (rate (16 * N) σ) (X x)) = first Y (16 * N * h) (rate (16 * N) σ) (X x)) ∧
            ∀ F ⊆ G, ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N,
              (1 - e) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ∑ x ∈ F, all_asked (hand Y (16 * N * h) (rate (16 * N) σ)) (ContinuousLinearMap.id ℂ Y) (X x) σ N (i₀ * σ) ∧
              ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |∑ x ∈ F, all_asked (hand Y (16 * N * h) (rate (16 * N) σ)) B (X x) σ N (i₀ * σ) - ∑ x ∈ F, (⟪done W i₀ (first Y (16 * N * h) (rate (16 * N) σ) (X x)), B (done W i₀ (first Y (16 * N * h) (rate (16 * N) σ) (X x)))⟫_ℂ).re| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have self : ∀ u v, ⟪(0 : Y →L[ℂ] Y) u, v⟫_ℂ = ⟪u, (0 : Y →L[ℂ] Y) v⟫_ℂ := fun u v => by simp
  obtain ⟨R, c₀, R0', c0, H⟩ := sharp_ticks sU sQ U0 Q0 D0 L0 Λ0 bend a₁ a₂ h₀ b₂ b₁ R0 hr sS sy sy₁ some even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun N N0 σ σ0 hN e e0 => ?_⟩
  obtain ⟨κ, κ0, κ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 4 * κ ≤ e := ⟨min 1 (e / 4), lt_min one_pos (by positivity), min_le_left _ _, by linarith [min_le_right 1 (e / 4)]⟩
  obtain ⟨κ', κ0', H⟩ := H N N0 σ σ0 hN κ κ0
  obtain ⟨h₁, -, sharp⟩ := even_sharp σ0 κ0' N0
  refine ⟨h₁, fun h h0 hh => ?_⟩
  have m0 := Nat.mul_pos (turns N0) h0
  have ω0 := rate_pos (turns N0) σ0
  obtain ⟨d₀, d0', H⟩ := H _ _ m0 ω0 (sharp h hh) 0 self
  refine ⟨d₀, d0', fun d d0 hd τ τ0 hτ => ?_⟩
  obtain ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, H⟩ := H d d0 hd τ τ0 hτ
  refine ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, fun K hK W => ⟨energy_self _ _ _ _, ?_⟩⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st, one, there, H⟩ := H K hK
  obtain ⟨T, hT⟩ : ∃ T, T = writes (turns N0) h0 σ0 (done W) := ⟨_, rfl⟩
  have still : ∀ y, T (set _ y) = set _ y := fun y => by rw [hT]; exact writes_set _ _ _ _ (done_zero W) y
  have now : ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N, ∀ w, hand Y (16 * N * h) (rate (16 * N) σ) (i₀ * σ) (T w) = done W i₀ (hand Y (16 * N * h) (rate (16 * N) σ) (i₀ * σ) w) := fun i₀ hi w => by rw [hT]; exact writes_hand _ _ _ _ (half_turn hi) w
  have forth : ∀ w, energy (turns N0) h0 σ0 (done W) (T w) = T (joint _ 0 _ w) := fun w => by rw [hT]; exact energy_writes _ _ _ _ w
  have back : ∀ w, joint _ 0 _ (T.symm w) = T.symm (energy (turns N0) h0 σ0 (done W) w) := fun w => by
    rw [← T.symm_apply_apply (joint _ 0 _ (T.symm w)), ← forth, T.apply_symm_apply]
  have size : ∀ q, ‖T (Ψ q)‖ ^ 2 = ‖Ψ q‖ ^ 2 := fun q => by rw [T.norm_map]
  refine ⟨fun q => T (Ψ q), fun i q => T (Ψ₁ i q), fun i j q => T (Ψ₂ i j q), carried (T.toContinuousLinearEquiv : Both (16 * N * h) Y →L[ℂ] Both (16 * N * h) Y) (content_carried _ forth) so, fun f => ?_, fun Ψ' Ψ₁' Ψ₂' so' st' => ?_, by simpa only [size] using there, fun s₀ k₀ => ?_⟩
  · beta_reduce
    rw [(st f).1, (st f).2, map_smul, map_smul, map_smul, still, still]
    exact ⟨rfl, rfl⟩
  · have e := one _ _ _ (carried (T.symm.toContinuousLinearEquiv : Both (16 * N * h) Y →L[ℂ] Both (16 * N * h) Y) (content_carried _ back) so') fun f => ⟨by
      show T.symm (Ψ' _) = _
      rw [(st' f).1, T.symm_apply_apply], by
      show T.symm (Ψ₁' 0 _) = _
      rw [(st' f).2, T.symm_apply_apply]⟩
    funext q
    rw [← e]
    exact (T.apply_symm_apply _).symm
  obtain ⟨G, hG, sum, rest, X, y₀, Q₀, i, j, said, all⟩ := H s₀ k₀
  have keep : ∀ x, heft K R M₀ (fun q => T (Ψ q)) x = heft K R M₀ Ψ x := heft_carried T K R M₀ Ψ
  have same : ∀ x, first Y (16 * N * h) (rate (16 * N) σ) (fun s => T (X x s)) = first Y (16 * N * h) (rate (16 * N) σ) (X x) := fun x => by
    have e := now 0 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (X x 0)
    rw [Int.cast_zero, zero_mul] at e
    exact e
  simp only [keep, size]
  refine ⟨G, hG, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun good => (hF x hx).2 ?_⟩, fun x s => T (X x s), Q₀, i, j, fun x hx => follows m0 ω0.ne' self _ T N0 σ0 κ0 (by linarith) now still (done_zero W) (said x hx), fun B hB x hx => ?_, fun F hF i₀ hi₀ => ⟨?_, fun B B1 => ?_⟩⟩
  · obtain ⟨X, y₀, Q₀, i, j, said⟩ := good
    exact ⟨_, Q₀, i, j, follows m0 ω0.ne' self _ T N0 σ0 κ0 (by linarith) now still (done_zero W) said⟩
  · have e := one _ _ _ (carried (each fun _ => B) (content_carried _ (joint_each B)) so) fun f => by
      rw [(st f).1, (st f).2, map_smul, map_smul, map_smul, each_set, each_set, (hB f).1, (hB f).2]
      exact ⟨rfl, rfl⟩
    rw [same]
    have x₀ := (said x hx).2.2.2.1 0 ⟨le_rfl, by positivity⟩
    have fix : each (fun _ => B) (X x 0) = X x 0 := by
      rw [x₀]
      exact told_fixed _ (fun q => congrFun e q) _ _ _ _ _ _ _ _
    show B (hand Y _ _ 0 (X x 0)) = hand Y _ _ 0 (X x 0)
    rw [← hand_each, fix]
  · have a := (all F hF i₀ hi₀).1
    simp only [asked_after (now i₀ hi₀), after_id]
    exact (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun x _ => sq_nonneg _)).trans a
  · have a := (all F hF i₀ hi₀).2 _ (after_le (done W i₀) B1)
    simp only [asked_after (now i₀ hi₀), same, ← after_inner]
    simp only [own_rest] at a
    have b : |∑ x ∈ F, (⟪y₀ x, after (done W i₀) B (y₀ x)⟫_ℂ).re - ∑ x ∈ F, (⟪first Y (16 * N * h) (rate (16 * N) σ) (X x), after (done W i₀) B (first Y (16 * N * h) (rate (16 * N) σ) (X x))⟫_ℂ).re| ≤ (κ * κ + 2 * κ) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      have t := said x (hF hx)
      rw [← t.2.2.2.2.2.1]
      exact first_answer m0 ω0.ne' t.2.2.2.2.2.2.1 (after_le (done W i₀) B1)
    refine (abs_sub_le _ _ _).trans ((add_le_add a b).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (shared κ0 κ1 hκ) (Finset.sum_nonneg fun x _ => sq_nonneg _)

#print axioms follows
#print axioms first_answer
#print axioms joint_each
#print axioms hand_each
#print axioms each_set
#print axioms shared
#print axioms half_turn
#print axioms turns
#print axioms steps
end Drivensteps
