import Clockacts

/- **A fixed unitary of the content carries everything that `Clockticks` says.**

A map of the content that does not depend on the size of space or on the fields can be taken through the equation without time.

**What is proved.**
* `carried`: if the map takes one energy of the content to another one, it takes solutions of the equation with the first energy to solutions with the second one.
* `told_carried`, `heft_carried`: what the state says along a history is carried in the same way, and the weight of a start stays the same if the map is unitary. `told_fixed`: what is true of the state at each place is true of what it says along a history.
* `crosses_any`, `across_any`: the histories of the universe do not depend on the energy of the content.
* `asked_after`: a question after a movement of the rest is another question before it.

**What this does not show.** That the histories do not feel the content is a property of this order in `K`: the content is light. It is not a result of this file. -/
namespace Statecarried
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks Evenclock Clockacts
open Samemark (first)
open Fieldenergy (join)

universe u

/-! ### A fixed map carries solutions to solutions -/

section carry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- **A map that does not depend on the place carries solutions to solutions**, if it takes one energy of the content to the other. -/
theorem carried {U : Set (ι → ℝ)} {K : ℝ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} {h' : (ι → ℝ) → W' →L[ℂ] W'} (T : W →L[ℂ] W') (c : ∀ q w, h' q (T w) = T (h q w)) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} {Ψ₂ : ι → ι → (ι → ℝ) → W} (s : Solves U K G b a r d V h Ψ Ψ₁ Ψ₂) :
    Solves U K G b a r d V h' (fun q => T (Ψ q)) (fun i q => T (Ψ₁ i q)) (fun i j q => T (Ψ₂ i j q)) where
  cont := T.continuous.comp_continuousOn s.cont
  cont₁ i := T.continuous.comp_continuousOn (s.cont₁ i)
  cont₂ i j := T.continuous.comp_continuousOn (s.cont₂ i j)
  slope i q hq := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (s.slope i q hq)
  slope₁ i j q hq := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (s.slope₁ i j q hq)
  equation q hq := by
    have e := congrArg T (s.equation q hq)
    simp only [map_add, map_smul, map_sum] at e
    rw [c]
    exact e

omit [DecidableEq ι] in
/-- What the state says along a history is carried too. -/
theorem told_carried [CompleteSpace W'] [CompleteSpace W] (T : W ≃ₗᵢ[ℂ] W') (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) : told K R q₀ p M c A (fun q => T (Ψ q)) s = T (told K R q₀ p M c A Ψ s) := by
  have h := T.toLinearIsometry.integral_comp_comm (μ := volume) fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q
  simp only [map_smul] at h
  exact h

omit [DecidableEq ι] in
/-- The weight of a start is not changed. -/
theorem heft_carried [CompleteSpace W'] [CompleteSpace W] (T : W ≃ₗᵢ[ℂ] W') (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (z : (ι → ℝ) × (ι → ℝ)) : heft K R M₀ (fun q => T (Ψ q)) z = heft K R M₀ Ψ z := by
  rw [heft, heft, begun, begun, beside_nil, beside_nil, told_carried, LinearIsometryEquiv.norm_map]

omit [DecidableEq ι] in
/-- What is true of the state at each place is true of what it says along a history. -/
theorem told_fixed [CompleteSpace W] (T : W →L[ℂ] W) {Ψ : (ι → ℝ) → W} (h : ∀ q, T (Ψ q) = Ψ q) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) : T (told K R q₀ p M c A Ψ s) = told K R q₀ p M c A Ψ s := by
  rw [told]
  by_cases i : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q
  · rw [← T.integral_comp_comm i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only [map_smul, h])
  · rw [integral_undef i, map_zero]
end carry

section cosmos
variable {n : ℕ} {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- The energy of the content is carried, if the energy in its own time is. -/
theorem content_carried {H : W →L[ℂ] W} {H' : W' →L[ℂ] W'} (T : W →L[ℂ] W') (c : ∀ w, H' (T w) = T (H w)) (q : Fin (n + 1) → ℝ) (w : W) : content (fun _ => H') q (T w) = T (content (fun _ => H) q w) := by
  show Real.exp (3 * q 0) • H' (T w) = T (Real.exp (3 * q 0) • H w)
  rw [c, T.map_smul_of_tower]

/-- **The histories of the universe do not depend on the energy of the content.** -/
theorem crosses_any {V N : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (E' : (Fin (n + 1) → ℝ) → W' →L[ℂ] W') {α₁ β₁ u t : ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (c : Crosses V E N α₁ β₁ u t z q p) : Crosses V E' N α₁ β₁ u t z q p :=
  ⟨c.times, ⟨c.course.goes, c.course.pushed⟩, c.start, c.stays, c.keeps, c.way⟩

theorem across_any {V : (Fin (n + 1) → ℝ) → ℝ} {H : W →L[ℂ] W} (H' : W' →L[ℂ] W') {α₁ β₁ t₀ τ δ : ℝ} {q q' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {i j : ℕ} {Q₀ : ℝ → Fin (n + 1) → ℝ} (a : Across V H α₁ β₁ t₀ τ δ q q' z i j Q₀) : Across V H' α₁ β₁ t₀ τ δ q q' z i j Q₀ := by
  obtain ⟨rule, u, t, P₀, c, r⟩ := a
  exact ⟨rule, u, t, P₀, crosses_any _ c, r⟩
end cosmos

/-! ### One history -/

section one
variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-- A rest without energy stays as it is. -/
theorem own_rest [CompleteSpace Y] (self : ∀ u v, ⟪(0 : Y →L[ℂ] Y) u, v⟫_ℂ = ⟪u, (0 : Y →L[ℂ] Y) v⟫_ℂ) (s : ℝ) (y : Y) : (own (0 : Y →L[ℂ] Y) self).go s y = y :=
  (Followed.driven_one (0 : Y →L[ℂ] Y) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self) (y := fun _ => y) (fun t => (hasDerivAt_const t y).congr_deriv (by simp)) s).symm

/-- The question `B`, asked after the movement `J`. -/
noncomputable def after (J : Y ≃ₗᵢ[ℂ] Y) (B : Y →L[ℂ] Y) : Y →L[ℂ] Y := (J.symm.toContinuousLinearEquiv : Y →L[ℂ] Y) ∘L B ∘L (J.toContinuousLinearEquiv : Y →L[ℂ] Y)

theorem after_inner (J : Y ≃ₗᵢ[ℂ] Y) (B : Y →L[ℂ] Y) (v : Y) : ⟪v, after J B v⟫_ℂ = ⟪J v, B (J v)⟫_ℂ := by
  rw [← J.inner_map_map]
  show ⟪J v, J (J.symm (B (J v)))⟫_ℂ = _
  rw [J.apply_symm_apply]

theorem after_le (J : Y ≃ₗᵢ[ℂ] Y) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) : ‖after J B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  show ‖J.symm (B (J v))‖ ≤ _
  rw [J.symm.norm_map]
  refine (B.le_opNorm _).trans ?_
  rw [J.norm_map]
  exact mul_le_mul_of_nonneg_right B1 (norm_nonneg _)

theorem after_id (J : Y ≃ₗᵢ[ℂ] Y) : after J (ContinuousLinearMap.id ℂ Y) = ContinuousLinearMap.id ℂ Y := ContinuousLinearMap.ext fun v => J.symm_apply_apply v

/-- If each answer is moved by `J`, the question `B` is the question `after J B` before the movement. -/
theorem asked_after {T : Both m Y → Both m Y} {J : Y ≃ₗᵢ[ℂ] Y} {b : ℝ} (h : ∀ w, hand Y m ω b (T w) = J (hand Y m ω b w)) (B : Y →L[ℂ] Y) (X : ℝ → Both m Y) (σ : ℝ) (N : ℕ) : all_asked (hand Y m ω) B (fun s => T (X s)) σ N b = all_asked (hand Y m ω) (after J B) X σ N b := by
  rw [all_asked, all_asked]
  exact Finset.sum_congr rfl fun i _ => by rw [h, after_inner]

/-- The rest at a start, read from the clock, is near any `y₀` beside which the clock is set there. -/
theorem first_near (m0 : 0 < m) (ω0 : ω ≠ 0) {X : ℝ → Both m Y} {y₀ : Y} {e : ℝ} (h : ‖X 0 - set m y₀‖ ≤ e * ‖X 0‖) : ‖y₀ - first Y m ω X‖ ≤ e * ‖X 0‖ ∧ ‖first Y m ω X‖ ≤ ‖X 0‖ := by
  have le : ∀ w, ‖hand Y m ω 0 w‖ ≤ ‖w‖ := fun w => ((hand Y m ω 0).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) (hand_le m0.ne' ω0 0))
  have a : hand Y m ω 0 (set m y₀) = y₀ := by
    rw [← showing_zero (ω := ω), hand_showing, sub_self, shown_zero m0, one_smul]
  refine ⟨?_, le _⟩
  have b : y₀ - first Y m ω X = hand Y m ω 0 (set m y₀ - X 0) := by rw [map_sub, a]; rfl
  rw [b]
  exact (le _).trans (by rwa [norm_sub_rev])

end one

#print axioms carried
#print axioms told_carried
#print axioms heft_carried
#print axioms told_fixed
#print axioms content_carried
#print axioms crosses_any
#print axioms across_any
#print axioms own_rest
#print axioms after_inner
#print axioms after_le
#print axioms after_id
#print axioms asked_after
#print axioms first_near
end Statecarried
