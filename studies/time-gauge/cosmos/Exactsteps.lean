import Sharptotal
import Statecarried
import Twomemories

/- **Steps and questions one after the other, exactly and at every size of space.**

`Drivensteps` and `Tworeadings` follow a clock that was set at one size of space. Their statements hold for large `K`, near this size, and up to small errors. Here the clock is not set. Clock and matter together have the energy zero instead, and the statements are exact.

**What is proved.**
1. `story`: a state of clock and matter that contains all steps at once. Under the condition that the clock shows the mark `i σ` the matter is `J i y` (`story_hand`), and all marks have the same weight. It has the energy zero for the energy `Clockacts.energy`, in which the clock does the steps (`story_zero`). This is the form in which Feynman and Kitaev write a whole computation into one state.
2. `exact_steps`: give such states as the start at one size of space, for all fields. Then exactly one state of the universe has this start, and it is such a story at every size and for all fields. So at every place the matter under the condition of the mark `i σ` is the matter under the condition of the mark `0` after the steps `1, …, i`, for every `K ≠ 0`, every smooth potential, and an energy with any continuous factor that depends on the size of space. This factor changes nothing, because the energy is zero on these states.
3. `exact_readings`: two questions one after the other. Two memories keep the answers, and one asks once, at a later mark, what they show. At every place they show `a` and `b` with the weight `‖P₂ b (… (P₁ a (… z)))‖²` that quantum theory gives for the two questions in this order.

The proof is short. `story` takes every state of the matter to a state of clock and matter with the energy zero. So it takes a state of the universe without this energy to one with it, and every start that is a story is reached in this way. The matter `y` at each place obeys the equation of a universe without clock and matter. So at each place the state is a history of the steps in the sense of Feynman and Kitaev, and the size of space and the fields do not act on it, and it does not act on them. The weights are those of `story_reads`, which is about clock, matter and memories alone.

So in these states the rule "ask under the condition of a mark" gives the right answers to two questions one after the other, at each place and without an error.

**What this does not show.** That the energy of clock and matter together is zero, and so sharp, is a condition on the start. The clock shows all marks equally at every size, so it does not say how large space is, and the steps are not tied to the history of space. The energy is made for the steps and is not the one of a known clock. The clock is ideal, the memories are put in, and that a written answer counts as an answer is the usual assumption. Nothing is said about a first question whose answer is not written down. -/
namespace Exactsteps
open scoped InnerProductSpace
open MeasureTheory Set Function Clockbeside Clockinside Everyfield Mostof Fieldexists Fieldwaves Evenclock Clockacts Statecarried Twomemories
open Fieldenergy (join)
universe u₀
variable {Y : Type u₀} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The lowest level of the clock beside the matter `y`. -/
noncomputable def lowest (Y : Type u₀) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} (m0 : 0 < m) : Y →L[ℂ] Both m Y :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin m => Y).symm : (Fin m → Y) →L[ℂ] Both m Y) ∘L ContinuousLinearMap.single ℂ (fun _ : Fin m => Y) ⟨0, m0⟩

theorem lowest_at {m : ℕ} (m0 : 0 < m) (y : Y) (k : Fin m) : lowest Y m0 y k = if k = ⟨0, m0⟩ then y else 0 := by
  show (Pi.single ⟨0, m0⟩ y : Fin m → Y) k = _
  rw [Pi.single_apply]

/-- In this state the clock shows all marks equally, beside the same matter. -/
theorem lowest_hand {m : ℕ} (m0 : 0 < m) (ω s : ℝ) (y : Y) : hand Y m ω s (lowest Y m0 y) = ((1 / √m : ℝ) : ℂ) • y := by
  rw [hand_at, Finset.sum_eq_single ⟨0, m0⟩ (fun k _ hk => by rw [lowest_at, if_neg hk, smul_zero]) fun h => absurd (Finset.mem_univ _) h, lowest_at, if_pos rfl]
  simp [OneTime.turn]

/-- It has the energy zero. -/
theorem lowest_zero {m : ℕ} (m0 : 0 < m) (ω : ℝ) (y : Y) : joint m (0 : Y →L[ℂ] Y) ω (lowest Y m0 y) = 0 := PiLp.ext fun k => by
  have e : joint m (0 : Y →L[ℂ] Y) ω (lowest Y m0 y) k = (0 : Y →L[ℂ] Y) (lowest Y m0 y k) + ((ω * (k : ℕ) : ℝ) : ℂ) • lowest Y m0 y k := rfl
  rw [e, lowest_at, ContinuousLinearMap.zero_apply, zero_add]
  split_ifs with h
  · rw [h]; simp
  · simp

section steps
variable {q p : ℕ} (q0 : 0 < q) (p0 : 0 < p) {σ : ℝ} (σ0 : 0 < σ) (J : ℤ → Y ≃ₗᵢ[ℂ] Y)

/-- **All steps in one state.** Beside each mark of the clock stands the matter after the steps up to this mark. -/
noncomputable def story : Y →L[ℂ] Both (q * p) Y := ((writes q0 p0 σ0 J).toContinuousLinearEquiv : Both (q * p) Y →L[ℂ] Both (q * p) Y) ∘L lowest Y (Nat.mul_pos q0 p0)

theorem story_at (y : Y) : story q0 p0 σ0 J y = writes q0 p0 σ0 J (lowest Y (Nat.mul_pos q0 p0) y) := rfl

/-- **Under the condition of the mark `i σ` the matter is `J i y`.** -/
theorem story_hand {i : ℤ} (h : 2 * |i| < q) (y : Y) : hand Y (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 J y) = ((1 / √(q * p : ℕ) : ℝ) : ℂ) • J i y := by
  rw [story_at, writes_hand q0 p0 σ0 J h, lowest_hand, map_smul]

/-- **This state has the energy zero**, for the energy in which the clock does the steps. -/
theorem story_zero (y : Y) : energy q0 p0 σ0 J (story q0 p0 σ0 J y) = 0 := by
  rw [story_at, energy_writes, lowest_zero, map_zero]

/-- The weight of each mark times the number of marks is the whole weight. -/
theorem story_norm (y : Y) : ‖story q0 p0 σ0 J y‖ = ‖y‖ := by
  rw [story_at, LinearIsometryEquiv.norm_map, PiLp.norm_eq_of_L2, Finset.sum_eq_single ⟨0, Nat.mul_pos q0 p0⟩ (fun k _ hk => by rw [lowest_at, if_neg hk]; simp) fun h => absurd (Finset.mem_univ _) h, lowest_at, if_pos rfl, Real.sqrt_sq (norm_nonneg _)]

theorem story_weight {i : ℤ} (h : 2 * |i| < q) (y : Y) : ((q * p : ℕ) : ℝ) * ‖hand Y (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 J y)‖ ^ 2 = ‖y‖ ^ 2 := by
  have m0 : (0 : ℝ) < (q * p : ℕ) := by exact_mod_cast Nat.mul_pos q0 p0
  rw [story_hand q0 p0 σ0 J h, norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt m0.le, one_pow, ← mul_assoc, mul_one_div_cancel m0.ne', one_mul]

/-- It has the energy zero also if the energy has a factor that depends on the size of space. -/
theorem story_still {n : ℕ} (c : ℝ → ℝ) (x : Fin (n + 1) → ℝ) (y : Y) : content (fun a => c a • energy q0 p0 σ0 J) x (story q0 p0 σ0 J y) = 0 := by
  rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, story_zero, smul_zero, smul_zero]
end steps
section universe'
variable [CompleteSpace Y] {n q p : ℕ} {σ : ℝ}

/-- **Steps in a universe without time, exactly and at every place.** A universe with one size and `n` fields has any smooth potential `V`. Clock and matter have the energy `energy …`, in which the clock does the steps `W i`, times any continuous factor `c a` that may depend on the size. At one size `a₀` the start is a story of all steps, for each value of the fields, and so is the slope. Then exactly one state has this start. At every place `x` of sizes and fields it is a story as well, with a matter `y x`, and `y` obeys the equation of a universe without clock and matter. The matter at the mark `i σ` is `y x` after the steps `W 1, …, W i`. All marks have the same weight. -/
theorem exact_steps (q0 : 0 < q) (p0 : 0 < p) (σ0 : 0 < σ) (W : ℤ → Y ≃ₗᵢ[ℂ] Y) {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) {c : ℝ → ℝ} (cc : Continuous c) (a₀ : ℝ)
    {y₀ y₁ : (Fin n → ℝ) → Y} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) y₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) :
    ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K metric 0 0 0 0 V (content fun a => c a • energy q0 p0 σ0 (done W)) Ψ Ψ₁ Ψ₂ ∧ (∀ f, Ψ (join a₀ f) = story q0 p0 σ0 (done W) (y₀ f) ∧ Ψ₁ 0 (join a₀ f) = story q0 p0 σ0 (done W) (y₁ f)) ∧
      (∀ Ψ' Ψ₁' Ψ₂', Strongweak.Solves univ K metric 0 0 0 0 V (content fun a => c a • energy q0 p0 σ0 (done W)) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
      ∃ y : (Fin (n + 1) → ℝ) → Y, (∀ f, y (join a₀ f) = y₀ f) ∧ (∃ y₁' y₂', Strongweak.Solves univ K metric 0 0 0 0 V (fun _ => (0 : Y →L[ℂ] Y)) y y₁' y₂') ∧
        ∀ x, Ψ x = story q0 p0 σ0 (done W) (y x) ∧ ‖Ψ x‖ = ‖y x‖ ∧ ∀ i : ℤ, 2 * |i| < q → hand Y (q * p) (rate q σ) (i * σ) (Ψ x) = ((1 / √(q * p : ℕ) : ℝ) : ℂ) • done W i (y x) := by
  obtain ⟨y, y', y'', so, st⟩ := every_start (E := fun _ => (0 : Y →L[ℂ] Y)) K0 sV contDiff_const a₀ s₀ s₁
  obtain ⟨E, hE⟩ : ∃ E : (Fin (n + 1) → ℝ) → Both (q * p) Y →L[ℂ] Both (q * p) Y, E = content fun a => c a • energy q0 p0 σ0 (done W) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Y →L[ℂ] Both (q * p) Y, T = story q0 p0 σ0 (done W) := ⟨_, rfl⟩
  have z : ∀ (x : Fin (n + 1) → ℝ) (w : Y), E x (T w) = T ((0 : Y →L[ℂ] Y) w) := fun x w => by
    rw [hE, hT, story_still, ContinuousLinearMap.zero_apply, map_zero]
  have ce : Continuous E := hE ▸ contDiff_zero.mp (content_smooth (m := 0) (contDiff_zero.mpr (cc.smul continuous_const)))
  have len : ∀ w, ‖T w‖ = ‖w‖ := fun w => by rw [hT, story_norm]
  have told : ∀ w (i : ℤ), 2 * |i| < q → hand Y (q * p) (rate q σ) (i * σ) (T w) = ((1 / √(q * p : ℕ) : ℝ) : ℂ) • done W i w := fun w i hi => by rw [hT, story_hand q0 p0 σ0 (done W) hi]
  rw [← hE, ← hT]
  have t := carried T z so
  refine ⟨_, _, _, t, fun f => ⟨congrArg T (st f).1, congrArg T (st f).2⟩, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous ce so' t st').1, y, fun f => (st f).1, ⟨y', y'', so⟩, fun x => ⟨rfl, len (y x), told (y x)⟩⟩

end universe'

section readings
variable {Z : Type u₀} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] {n q p u v : ℕ} {σ : ℝ}

omit [CompleteSpace Z] in
/-- One mark of `m` has the part `1 / m` of the weight. -/
theorem part_weight {m : ℕ} (m0 : 0 < m) (w : Kept u v Z) (k : Fin (u + 1) × Fin (v + 1)) : (m : ℝ) * ‖(((1 / √(m : ℝ) : ℝ) : ℂ) • w) k‖ ^ 2 = ‖w k‖ ^ 2 := by
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  rw [PiLp.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt m1.le, one_pow, ← mul_assoc, mul_one_div_cancel m1.ne', one_mul]

omit [CompleteSpace Z] in
/-- Blank memories do not change the length. -/
theorem blank_norm (w : Z) : ‖blank u v Z w‖ = ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single (0, 0) (fun k _ hk => by rw [blank_at, if_neg hk]; simp) fun h => absurd (Finset.mem_univ _) h, blank_at, if_pos rfl, Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace Z] in
/-- **What the memories show in a story of two questions.** -/
theorem story_reads (q0 : 0 < q) (p0 : 0 < p) (σ0 : 0 < σ) (U : ℤ → Z ≃ₗᵢ[ℂ] Z) {P₁ : Fin u → Z →L[ℂ] Z} {P₂ : Fin v → Z →L[ℂ] Z} (hP₁ : Question P₁) (hP₂ : Question P₂) {i₁ i₂ : ℤ} (pos : 0 < i₁) (later : i₁ < i₂) (w : Z) {i : ℤ} (hi : 2 * |i| < q) :
        (i < i₁ → ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w)) (0, 0)‖ ^ 2 = ‖w‖ ^ 2) ∧
        (i₁ ≤ i → i < i₂ → ∀ a : Fin u, ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w)) (a.succ, 0)‖ ^ 2 = ‖P₁ a (done U i₁ w)‖ ^ 2) ∧
        (i₂ ≤ i → ∀ (a : Fin u) (b : Fin v), ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w)) (a.succ, b.succ)‖ ^ 2 = ‖P₂ b (between U i₁ i₂ (P₁ a (done U i₁ w)))‖ ^ 2) := by
  have told : ∀ k, ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w)) k‖ ^ 2 = ‖done (recording U hP₁ hP₂ i₁ i₂) i (blank u v Z w) k‖ ^ 2 := fun k => by
    rw [story_hand q0 p0 σ0 _ hi]
    exact part_weight (Nat.mul_pos q0 p0) _ k
  refine ⟨fun l => ?_, fun l l' a => ?_, fun l a b => ?_⟩
  · rw [told, blank_first U hP₁ hP₂ pos later l]
  · rw [told, shows_one U hP₁ hP₂ pos later l l']
  · rw [told, shows_both U hP₁ hP₂ pos later l]

/-- **Two questions one after the other, exactly and at every place.** The matter is `Z` with two memories. It moves by any unitary steps `U i`. The energy writes the answer to `P₁` into the first memory at the step `i₁ > 0`, and the answer to `P₂` into the second one at the step `i₂ > i₁`. At one size `a₀` the start is a story of all this with blank memories. Then exactly one state has this start. At every place `x` ask once, at a mark `i σ` of the clock, what the memories show. The state is there a story with the matter `z x` of this place, and `z` obeys the equation of a universe without clock and matter. With the number `q p` of the marks:
1. before the step `i₁` both memories are blank;
2. from `i₁` until `i₂` the first one shows `a` with the weight of `P₁ a` after the steps up to `i₁`, and the second one is blank;
3. from `i₂` on they show `a` and `b` with the weight of `P₂ b` after the steps from `i₁` to `i₂` after `P₁ a` after the steps up to `i₁`. -/
theorem exact_readings (q0 : 0 < q) (p0 : 0 < p) (σ0 : 0 < σ) (U : ℤ → Z ≃ₗᵢ[ℂ] Z) {P₁ : Fin u → Z →L[ℂ] Z} {P₂ : Fin v → Z →L[ℂ] Z} (hP₁ : Question P₁) (hP₂ : Question P₂) {i₁ i₂ : ℤ} (pos : 0 < i₁) (later : i₁ < i₂) {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) {c : ℝ → ℝ} (cc : Continuous c) (a₀ : ℝ)
    {z₀ z₁ : (Fin n → ℝ) → Z} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) z₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) z₁) :
    ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K metric 0 0 0 0 V (content fun a => c a • energy q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂))) Ψ Ψ₁ Ψ₂ ∧
      (∀ f, Ψ (join a₀ f) = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z₀ f)) ∧ Ψ₁ 0 (join a₀ f) = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z₁ f))) ∧
      (∀ Ψ' Ψ₁' Ψ₂', Strongweak.Solves univ K metric 0 0 0 0 V (content fun a => c a • energy q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂))) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
      ∃ z : (Fin (n + 1) → ℝ) → Z, (∀ f, z (join a₀ f) = z₀ f) ∧ (∃ z₁' z₂', Strongweak.Solves univ K metric 0 0 0 0 V (fun _ => (0 : Z →L[ℂ] Z)) z z₁' z₂') ∧
        ∀ x, Ψ x = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z x)) ∧ ‖Ψ x‖ = ‖z x‖ ∧ ∀ i : ℤ, 2 * |i| < q →
        (i < i₁ → ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ x) (0, 0)‖ ^ 2 = ‖z x‖ ^ 2) ∧
        (i₁ ≤ i → i < i₂ → ∀ a : Fin u, ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ x) (a.succ, 0)‖ ^ 2 = ‖P₁ a (done U i₁ (z x))‖ ^ 2) ∧
        (i₂ ≤ i → ∀ (a : Fin u) (b : Fin v), ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ x) (a.succ, b.succ)‖ ^ 2 = ‖P₂ b (between U i₁ i₂ (P₁ a (done U i₁ (z x))))‖ ^ 2) := by
  obtain ⟨z, z', z'', so, st⟩ := every_start (E := fun _ => (0 : Z →L[ℂ] Z)) K0 sV contDiff_const a₀ s₀ s₁
  obtain ⟨R, hR⟩ : ∃ R, R = recording U hP₁ hP₂ i₁ i₂ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin (n + 1) → ℝ) → Both (q * p) (Kept u v Z) →L[ℂ] Both (q * p) (Kept u v Z), E = content fun a => c a • energy q0 p0 σ0 (done R) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Z →L[ℂ] Both (q * p) (Kept u v Z), ∀ w, T w = story q0 p0 σ0 (done R) (blank u v Z w) := ⟨story q0 p0 σ0 (done R) ∘L blank u v Z, fun _ => rfl⟩
  have e : ∀ (x : Fin (n + 1) → ℝ) (w : Z), E x (T w) = T ((0 : Z →L[ℂ] Z) w) := fun x w => by
    rw [hE, hT, story_still, ContinuousLinearMap.zero_apply, map_zero]
  have ce : Continuous E := hE ▸ contDiff_zero.mp (content_smooth (m := 0) (contDiff_zero.mpr (cc.smul continuous_const)))
  have told := fun (w : Z) (i : ℤ) (hi : 2 * |i| < q) => story_reads q0 p0 σ0 U hP₁ hP₂ pos later w hi
  have len : ∀ w : Z, ‖T w‖ = ‖w‖ := fun w => by rw [hT, story_norm, blank_norm]
  rw [← hR, ← hE]
  rw [← hR] at told
  simp only [← hT] at told ⊢
  have t := carried T e so
  exact ⟨_, _, _, t, fun f => ⟨congrArg T (st f).1, congrArg T (st f).2⟩, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous ce so' t st').1, z, fun f => (st f).1, ⟨z', z'', so⟩, fun x => ⟨rfl, len (z x), told (z x)⟩⟩

end readings

#print axioms lowest_at
#print axioms lowest_hand
#print axioms lowest_zero
#print axioms story_at
#print axioms story_hand
#print axioms story_zero
#print axioms story_norm
#print axioms story_weight
#print axioms story_still
#print axioms exact_steps
#print axioms part_weight
#print axioms blank_norm
#print axioms story_reads
#print axioms exact_readings
end Exactsteps
