import Drivensteps
import Twomemories

/- **Two questions one after the other, in a universe whose equation has no time.**

An old objection to time from a clock inside a state without time (Kuchař 1992) is that the rule "ask under the condition that the clock shows the mark" gives wrong answers to two questions one after the other. A known reply is that one never asks twice. What was found first is written into a memory, the memory is a part of the matter, and one asks only once, later, what the memories show. This file proves that this reply works in the universe of `Clockticks`, where the size of space and the fields are quantum variables too.

**What is proved.** `two_readings`. The equation has no time, and the state is one. At the size `a₀` of space the clock shows zero, any matter `Z` is in the state `z`, and two memories beside it are blank. The matter moves by any unitary steps `V i`, for example by its own energy for the time `σ` (`own_step`, `own_done`, `own_between`). At the step `i₁` the answer to a first question `P₁` is written into the first memory, and at the later step `i₂` the answer to a second question `P₂` into the second one (`Twomemories.recording`). All this is done by one energy of clock, matter and memories that does not change (`Clockacts.energy`). No question is asked at the marks of the steps `i₁` and `i₂`, and no state is replaced by another one.
Now ask once, under the condition that the clock shows a mark `i₀ σ`, what the memories show. Add up the answers of the good histories at the moments `k σ` with `|k| < N`, without naming one.
* Before the step `i₁` both memories are blank.
* From `i₁` until `i₂` the first memory shows `a` with the weight `‖P₁ a (V … z₀)‖²`, and the second one is blank.
* From `i₂` on, for marks below `N σ`, they show `a` and `b` with the weight `‖P₂ b (V … (P₁ a (V … z₀)))‖²`. This is what quantum theory says for two questions one after the other. The order is right: the steps between the questions stand between them, and the first question has acted on what the second one finds. `Twomemories.both_all` says that these weights add up to the whole.
Here `z₀` is the matter at the start of the history. What is true of the matter at the size `a₀` for all fields is true of `z₀`. The errors are at most the part `e` of the weight.

The idea is not new, and no priority is claimed. That the answers can be kept in a memory and read once is in Giovannetti, Lloyd and Maccone (2015). Gambini, Porto, Pullin and Torterolo (2009) answer the same objection with a clock and quantities that the equation leaves unchanged. An energy without time that does one step after the other is in Feynman (1985). What is added is that the formula holds, with these errors, for the state of a universe in which the size of space and the fields are quantum variables. The proof is the change of variables of `Drivensteps`, by one unitary that is the same at all places, and no new estimate for the universe is made.

**What this does not show.** The energy is made for this purpose and is not the one of a known clock. The clock is ideal and is not disturbed by what it does. Clock, memories, and the writing are put in, and so is the rule to ask under the condition of a mark. The packets with which the state is asked belong to one moment of a history each. Nothing is said about two questions of which the first is not written down. That a written answer is a fact for somebody is not derived. All limits of `Clockticks` and `Drivensteps` stay. -/
namespace Tworeadings
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks Evenclock Clockacts Statecarried Drivensteps Twomemories
open Samemark (first)
open Fieldenergy (join)

universe u₀
variable {n u v : ℕ} {Z : Type u₀} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-! ### Steps of the matter by its own energy -/

/-- The movement `G` for the time `σ` as one step. For `G = Clockinside.own g self` this is the movement by the energy `g`. -/
noncomputable def own_step (G : Joined.Motion Z) (σ : ℝ) : Z ≃ₗᵢ[ℂ] Z := LinearIsometryEquiv.ofSurjective (G.go σ) fun z => ⟨G.go (-σ) z, G.back σ z⟩

/-- **After `i` such steps the matter has moved for the time `i σ`.** -/
theorem own_done (G : Joined.Motion Z) (σ : ℝ) (i : ℤ) (z : Z) : done (fun _ => own_step G σ) i z = G.go (i * σ) z := by
  have step : ∀ (i : ℤ), G.go ((i + 1 : ℤ) * σ) z = own_step G σ (G.go (i * σ) z) := fun i => by
    show _ = G.go σ (G.go (i * σ) z)
    rw [← G.add, show σ + (i : ℝ) * σ = ((i + 1 : ℤ) : ℝ) * σ by push_cast; ring]
  induction i using Int.induction_on with
  | zero => rw [done_zero, Int.cast_zero, zero_mul, G.zero]
  | succ i ih => rw [done_next, ih, step]
  | pred i ih =>
    refine (own_step G σ).injective ?_
    rw [← step, ← done_next (fun _ => own_step G σ), sub_add_cancel, ih]

/-- Between the steps `s` and `i` it has moved for the time `(i - s) σ`. -/
theorem own_between (G : Joined.Motion Z) (σ : ℝ) (s i : ℤ) (z : Z) : between (fun _ => own_step G σ) s i z = G.go ((i - s) * σ) z := by
  have e : z = done (fun _ => own_step G σ) s (G.go (-(s * σ)) z) := by rw [own_done, G.back]
  conv_lhs => rw [e]
  rw [between_done, own_done, ← G.add, show (i : ℝ) * σ + -(s * σ) = (i - s) * σ by ring]

/-! ### Two questions -/

/-- A smooth state of the matter beside blank memories is smooth. -/
theorem blank_smooth {m : ℕ} {z : (Fin n → ℝ) → Z} (h : ContDiff ℝ m z) : ContDiff ℝ m fun f => blank u v Z (z f) :=
  ((blank u v Z).restrictScalars ℝ).contDiff.comp h

/-- Blank memories do not hide the matter. -/
theorem blank_some {z : Z} (h : z ≠ 0) : blank u v Z z ≠ 0 := fun e => h (by
  have a := congrArg (fun w : Kept u v Z => w (0, 0)) e
  simpa only [blank_at, if_true] using a)

/-- Blank memories do not change the length. -/
theorem blank_length (w : Z) : ‖blank u v Z w‖ = ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single (0, 0) (fun k _ hk => by rw [blank_at, if_neg hk]; simp) fun h => absurd (Finset.mem_univ _) h, blank_at, if_pos rfl, Real.sqrt_sq (norm_nonneg _)]

/-- A question about the matter, asked of the part with blank memories. -/
noncomputable def lift (u v : ℕ) (B : Z →L[ℂ] Z) : Kept u v Z →L[ℂ] Kept u v Z := blank u v Z ∘L B ∘L PiLp.proj 2 (fun _ : Fin (u + 1) × Fin (v + 1) => Z) (0, 0)

/-- What is true of the matter is true of the matter beside blank memories. -/
theorem lift_fixes {B : Z →L[ℂ] Z} {z : Z} (h : B z = z) : lift u v B (blank u v Z z) = blank u v Z z := by
  show blank u v Z (B (blank u v Z z (0, 0))) = _
  rw [blank_at, if_pos rfl, h]

/-- What is true of the matter beside blank memories is true of the matter. -/
theorem lift_true {B : Z →L[ℂ] Z} {z : Z} (keep : lift u v B (blank u v Z z) = blank u v Z z) : B z = z := by
  have e : blank u v Z (B (blank u v Z z (0, 0))) (0, 0) = blank u v Z z (0, 0) := congrArg (fun x : Kept u v Z => x (0, 0)) keep
  simpa only [blank_at, if_true] using e

/-- **What the memories show is a length.** If the answers to the question "do the memories show `c`" are known up to `E`, and the part that shows `c` has the length of `T x`, then the sum is the sum of the squares of these lengths. -/
theorem read {X : Type*} {F : Finset X} {s E : ℝ} (c : Fin (u + 1) × Fin (v + 1)) {w : X → Kept u v Z} {T : X → Z} (same : ∀ x ∈ F, ‖w x c‖ = ‖T x‖) (h : |s - ∑ x ∈ F, (⟪w x, memories c (w x)⟫_ℂ).re| ≤ E) : |s - ∑ x ∈ F, ‖T x‖ ^ 2| ≤ E := by
  have e : ∑ x ∈ F, (⟪w x, memories c (w x)⟫_ℂ).re = ∑ x ∈ F, ‖T x‖ ^ 2 := Finset.sum_congr rfl fun x hx => by rw [memories_inner, same x hx]
  rwa [e] at h

/-- **Two questions one after the other, in a state without time.** The universe, the start at the size `a₀`, the clock and the order of the choices are those of `Drivensteps.steps`. The matter is `Z` with two memories, one for `u` answers and one for `v` answers. At the start `Z` is in the state `z`, and both memories are blank.

`V i` are any unitary steps of `Z`. `P₁` and `P₂` are any two questions with finitely many answers, given by orthogonal projections that add up to the identity. `recording` does `V i` at each step `i`, writes the answer to `P₁` at the step `i₁ > 0`, and writes the answer to `P₂` at the step `i₂ > i₁`. Exactly one state has this start. Nearly all of what it says near the size `a₀` comes from starts `G` that are followed by the clock, as in `Drivensteps.steps`. At each start `x` in `G` the memories are blank and the matter is `z₀ x`. What is true of `z f` and `z₁ f` for all fields is true of `z₀ x`.

Take any of these starts together, and any mark `i₀ σ` with `-N < i₀ < N`. Ask once, at this mark, what the memories show, and add up the answers of all histories at the `2 N - 1` moments `k σ`. Up to the part `e` of the weight the answers to the question that always gets yes are the whole weight of the `z₀ x`, and:
1. for `i₀ < i₁` both memories are blank, with the whole weight of the `z₀ x`;
2. for `i₁ ≤ i₀ < i₂` the first memory shows `a` and the second one is blank with the weight of `P₁ a` after the steps up to `i₁`;
3. for `i₀ ≥ i₂` they show `a` and `b` with the weight of `P₂ b` after the steps from `i₁` to `i₂` after `P₁ a` after the steps up to `i₁`. -/
theorem two_readings [CompleteSpace Z] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {z z₁ : (Fin n → ℝ) → Z} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sz : ContDiff ℝ (2 * n + 2 : ℕ) z) (sz₁ : ContDiff ℝ (2 * n + 2 : ℕ) z₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (z f ≠ 0 ∨ z₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ (N : ℕ) (N0 : 0 < N) (σ : ℝ) (σ0 : 0 < σ), N * σ ≤ t₀ → ∀ e : ℝ, 0 < e → ∃ h₁ : ℕ, ∀ (h : ℕ) (h0 : 0 < h), h₁ ≤ h → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → τ ≤ σ → ∃ q p M c A q' p' M' c' A', ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ (V : ℤ → Z ≃ₗᵢ[ℂ] Z) (P₁ : Fin u → Z →L[ℂ] Z) (P₂ : Fin v → Z →L[ℂ] Z) (hP₁ : Question P₁) (hP₂ : Question P₂) (i₁ i₂ : ℤ), 0 < i₁ → i₁ < i₂ → (∀ w w', ⟪energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂)) w, w'⟫_ℂ = ⟪w, energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂)) w'⟫_ℂ) ∧
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂))) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set (16 * N * h) (blank u v Z (z f)) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set (16 * N * h) (blank u v Z (z₁ f))) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂))) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬∃ X Q₀ i j, Follows (ours U Q D L k) (energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂))) (done (recording V hP₁ hP₂ i₁ i₂)) (rate (16 * N) σ) α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X Q₀ i j) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (z₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Z) (X : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both (16 * N * h) (Kept u v Z)) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ),
            (∀ x ∈ G, Follows (ours U Q D L k) (energy (turns N0) h0 σ0 (done (recording V hP₁ hP₂ i₁ i₂))) (done (recording V hP₁ hP₂ i₁ i₂)) (rate (16 * N) σ) α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) (X x) (Q₀ x) (i x) (j x)) ∧
            (∀ x ∈ G, first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x) = blank u v Z (z₀ x)) ∧
            (∀ B : Z →L[ℂ] Z, (∀ f, B (z f) = z f ∧ B (z₁ f) = z₁ f) → ∀ x ∈ G, B (z₀ x) = z₀ x) ∧
            ∀ F ⊆ G, ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N,
              (1 - e) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ∑ x ∈ F, all_asked (hand (Kept u v Z) (16 * N * h) (rate (16 * N) σ)) (ContinuousLinearMap.id ℂ _) (X x) σ N (i₀ * σ) ∧
              |∑ x ∈ F, all_asked (hand (Kept u v Z) (16 * N * h) (rate (16 * N) σ)) (ContinuousLinearMap.id ℂ _) (X x) σ N (i₀ * σ) - ∑ x ∈ F, ‖z₀ x‖ ^ 2| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
              (i₀ < i₁ → |∑ x ∈ F, all_asked (hand (Kept u v Z) (16 * N * h) (rate (16 * N) σ)) (memories (0, 0)) (X x) σ N (i₀ * σ) - ∑ x ∈ F, ‖z₀ x‖ ^ 2| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
              (i₁ ≤ i₀ → i₀ < i₂ → ∀ a : Fin u, |∑ x ∈ F, all_asked (hand (Kept u v Z) (16 * N * h) (rate (16 * N) σ)) (memories (a.succ, 0)) (X x) σ N (i₀ * σ) - ∑ x ∈ F, ‖P₁ a (done V i₁ (z₀ x))‖ ^ 2| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
              (i₂ ≤ i₀ → ∀ (a : Fin u) (b : Fin v), |∑ x ∈ F, all_asked (hand (Kept u v Z) (16 * N * h) (rate (16 * N) σ)) (memories (a.succ, b.succ)) (X x) σ N (i₀ * σ) - ∑ x ∈ F, ‖P₂ b (between V i₁ i₂ (P₁ a (done V i₁ (z₀ x))))‖ ^ 2| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x)) := by
  have some' : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (blank u v Z (z f) ≠ 0 ∨ blank u v Z (z₁ f) ≠ 0) := some.imp fun f h => ⟨h.1, h.2.imp blank_some blank_some⟩
  obtain ⟨R, c₀, R0', c0, H⟩ := steps sU sQ U0 Q0 D0 L0 Λ0 bend a₁ a₂ h₀ b₂ b₁ R0 hr sS (blank_smooth (u := u) (v := v) sz) (blank_smooth sz₁) some' even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun N N0 σ σ0 hN e e0 => ?_⟩
  obtain ⟨h₁, H⟩ := H N N0 σ σ0 hN e e0
  refine ⟨h₁, fun h h0 hh => ?_⟩
  obtain ⟨d₀, d0', H⟩ := H h h0 hh
  refine ⟨d₀, d0', fun d d0 hd τ τ0 hτ => ?_⟩
  obtain ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, H⟩ := H d d0 hd τ τ0 hτ
  refine ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, fun K hK V P₁ P₂ hP₁ hP₂ i₁ i₂ pos later => ?_⟩
  obtain ⟨self, Ψ, Ψ₁, Ψ₂, so, st, one, there, H⟩ := H K hK (recording V hP₁ hP₂ i₁ i₂)
  refine ⟨self, Ψ, Ψ₁, Ψ₂, so, st, one, there, fun s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest, X, Q₀, i, j, said, keep, all⟩ := H s₀ k₀
  have start : ∀ x ∈ G, first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x) = blank u v Z (first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x) (0, 0)) := fun x hx => blank_of (keep (memories (0, 0)) (fun f => ⟨memories_blank _, memories_blank _⟩) x hx)
  refine ⟨G, hG, sum, rest, fun x => first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x) (0, 0), X, Q₀, i, j, said, start, fun B hB x hx => lift_true (u := u) (v := v) ?_, fun F hF i₀ hi₀ => ⟨(all F hF i₀ hi₀).1, ?_, fun l => ?_, fun l l' a => ?_, fun l a b => ?_⟩⟩
  · rw [← start x hx]
    exact keep (lift u v B) (fun f => ⟨lift_fixes (hB f).1, lift_fixes (hB f).2⟩) x hx
  · have whole := (all F hF i₀ hi₀).2 (ContinuousLinearMap.id ℂ _) ContinuousLinearMap.norm_id_le
    have e : ∑ x ∈ F, (⟪done (recording V hP₁ hP₂ i₁ i₂) i₀ (first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x)), ContinuousLinearMap.id ℂ _ (done (recording V hP₁ hP₂ i₁ i₂) i₀ (first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x)))⟫_ℂ).re = ∑ x ∈ F, ‖first (Kept u v Z) (16 * N * h) (rate (16 * N) σ) (X x) (0, 0)‖ ^ 2 := Finset.sum_congr rfl fun x hx => by
      rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, start x (hF hx), blank_length, blank_at, if_pos rfl]
      norm_cast
    rwa [e] at whole
  · refine read (0, 0) (fun x hx => ?_) ((all F hF i₀ hi₀).2 _ (memories_le _))
    rw [start x (hF hx)]
    exact (blank_first V hP₁ hP₂ pos later l _).trans (by rw [blank_at, if_pos rfl])
  · refine read (a.succ, 0) (fun x hx => ?_) ((all F hF i₀ hi₀).2 _ (memories_le _))
    rw [start x (hF hx)]
    exact shows_one V hP₁ hP₂ pos later l l' _ a
  · refine read (a.succ, b.succ) (fun x hx => ?_) ((all F hF i₀ hi₀).2 _ (memories_le _))
    rw [start x (hF hx)]
    exact shows_both V hP₁ hP₂ pos later l _ a b

#print axioms own_done
#print axioms own_between
#print axioms blank_smooth
#print axioms blank_some
#print axioms blank_length
#print axioms lift_fixes
#print axioms lift_true
#print axioms read
#print axioms two_readings
end Tworeadings
