import Atomalways
import Howstrong

/- **In every unchanging state, matter in strong light changes.** This puts the parts together. `Howstrong` divides an unchanging state of light and matter into histories in which the waves go on, and says how strong the waves are in them. `Ownfiner` divides these histories further, until the matter has a state of its own in each of them. `Everystate` says that the matter then changes at least as much as the light is strong. -/
namespace Alwaysmoves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (Moving sizes does)
open Standstill Restless Onlyeven Samepitch Ownstate Everystate

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The matter changes in the histories of the state `Φ`.** There is a division of `Φ` into histories in which the waves go on and the matter has a state of its own that obeys Schrödinger's equation (`Owned`, up to the time `T` and the error `δ`). And some quantity `B` of the matter with a size of at most one changes in them, added up over the histories, by more than `c` times the mean amplitude of the wave `i` in the state `Φ`, up to `δ`. The amplitude is measured in units of `N i` quanta and counted up to one. -/
def Changes (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T δ c : ℝ) (i : κ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q), Owned f R U E a N s Φ T δ χ w ρ q ∧
    ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c * (⟪Φ, dim i (N i) Φ⟫_ℂ).re - δ < stir (fun _ => U) χ (beside (E B)) t

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

omit [CompleteSpace Q] in
/-- A larger error is allowed. -/
theorem Owned.less (h : Owned f R U E a N s Φ T ε χ w ρ q) (e0 : 0 ≤ ε) {δ : ℝ} (le : ε ≤ δ) : Owned f R U E a N s Φ T δ χ w ρ q where
  phases := h.phases
  strengths := h.strengths
  chances := h.chances
  goes t t0 tT k hk := (h.goes t t0 tT k hk).trans (pow_le_pow_left₀ e0 le 2)
  keeps t t0 tT k hk := (h.keeps t t0 tT k hk).trans (pow_le_pow_left₀ e0 le 2)
  shows t t0 tT X := (h.shows t t0 tT X).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  obeys t t0 tT m hm := (h.obeys t t0 tT m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_left le t0) 2)
  unit := h.unit
  own := h.own

omit [CompleteSpace Q] [CompleteSpace W] [Countable κ] in
/-- If the change cannot be small, then something changes. -/
theorem something {b : ℝ} (h : ∀ y, Calm U E χ T y → b < y) : ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ b < stir (fun _ => U) χ (beside (E B)) t := by
  by_contra none
  push_neg at none
  exact lt_irrefl _ (h b fun B hB t t0 tT => none B hB t t0 tT)

omit [CompleteSpace W] in
/-- At the time zero the law without interaction does nothing. -/
theorem law_start (start : ∀ v, R 0 v = v) (x : Field κ W) : law f R 0 x = x := Stored.same fun n => by
  rw [Atomlight.law_at, start, mul_zero, turn_zero, one_smul]

/-- **Every history can be divided until the matter has a state of its own in it**, for the matter inside the larger thing `W`. This is what `Ownfiner` proves for a box and for a closed universe. -/
def Finer (f : κ → ℝ) (s : Finset κ) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (Allowed : (ℝ → W ≃ₗᵢ[ℂ] W) → Prop) : Prop :=
  ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ),
    Allowed R → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → Moving f R U (fun k => E (a k)) N s Φ T ε₁ χ w ρ →
      ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ W) (q : J × I → Q), Owned f R U E a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ ∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2

/-- **The parts together.** If every history can be divided in this way, then the matter changes in every state that never changes, at least as much as the light of the wave `i` is strong in this state. -/
theorem engine [DecidableEq κ] [FiniteDimensional ℂ Q] {γ : ℝ} (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) (hE : Inside E) {Allowed : (ℝ → W ≃ₗᵢ[ℂ] W) → Prop}
    (cont : ∀ R, Allowed R → ∀ v, Continuous fun t => R t v) (start : ∀ R, Allowed R → ∀ v, R 0 v = v) (rate : ∀ R, Allowed R → ∀ B, Rate R (E B) (E (Complex.I • acts h B))) (finer : Finer f s E a Allowed) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Allowed R → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Changes f R U E a N s Φ T δ c i := by
  obtain ⟨c, c0, all⟩ := division_moves (W := W) sp h a hi bright
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  set δ₁ := δ / (2 * (c + 1)) with hδ
  have d0 : 0 < δ₁ := by positivity
  have dd : (c + 1) * δ₁ = δ / 2 := by rw [hδ]; field_simp
  have le1 : δ₁ ≤ δ := by nlinarith
  obtain ⟨T, ε, T0, ε0, le, all⟩ := all δ₁ d0
  obtain ⟨ε₁, e0, split⟩ := finer T ε T0.le ε0
  have G0 : 0 ≤ ∑ k ∈ s, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨N₀, there⟩ := Howstrong.moving_strong (κ := κ) (W := W) T0.le G0 (lt_min e0 d0)
  refine ⟨T, T0, N₀, fun R U N Φ ok hU one rest big => ?_⟩
  obtain ⟨J, x, χ, w, ρ, mov, strong, _⟩ := there f R U (fun k => E (a k)) N s Φ hU one rest big (Finset.sum_le_sum fun k _ => hE.small (a k))
  obtain ⟨I, y, χ', q, own, sum⟩ := split R U N Φ J x χ w ρ ok hU (Restless.less mov (lt_min e0 d0).le (min_le_left _ _))
  refine ⟨J × I, inferInstance, χ', fun x => w x.1, fun x => ρ x.1, q, Owned.less own ε0.le (le.trans le1), something fun z calm => ?_⟩
  have k := all E R U N Φ (J × I) inferInstance χ' _ _ q hE (cont R ok) (fun x => (hU.start x).trans (law_start (start R ok) x)) (rate R ok) own z calm i hi rfl
  have e : ∑ x : J × I, ρ x.1 i * ‖χ' x‖ ^ 2 = ∑ j, ρ j i * ‖χ j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => by rw [← sum j, Finset.mul_sum]
  rw [e] at k
  have g := (abs_le.mp ((strong i hi).trans (min_le_right ε₁ δ₁))).1
  have m := mul_le_mul_of_nonneg_left g c0.le
  linarith

#print axioms Owned.less
#print axioms something
#print axioms law_start
#print axioms engine
end Alwaysmoves
