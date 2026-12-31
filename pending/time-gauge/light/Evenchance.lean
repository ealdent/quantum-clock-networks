import Onlyeven
import Evenatom

/- **An atom in a closed universe goes up and down, or it is up in one half of all cases.** This is `Onlyeven` for one quantity of the matter (`matter_even`) and for an atom with two levels (`half`). The state of the universe can be any state that never changes. -/
namespace Evenchance
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Stored (same at_add at_smul)
open Waveclocks (Field law beside)
open Lawstands (Two level)
open Movedatom (upper)
open Inquanta (flip upper_at upper_sym)
open Populated (sizes does)
open Truelight (glow)
open Standstill Onlyeven
open Evenmix (Whole tr tr_step tr_one)

section any
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- A constant energy changes nothing about what commutes. -/
theorem shift {A X : Q →L[ℂ] Q} {e w : ℂ} (h : (e • 1 + w • A) * X = X * (e • 1 + w • A)) : (w • A) * X = X * (w • A) := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h
  exact add_left_cancel h

variable [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {κ : Type*} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {J : Type} [Fintype J] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {χ : J → Field κ W} {r : J → ℝ}

omit [CompleteSpace Q] in
/-- What an even chance says about one quantity `X` with the even mean `v`. -/
theorem even_shown {z t : ℝ} (z0 : 0 ≤ z) (r0 : ∀ j, 0 ≤ r j) (h : Even U E χ r z t) {X : Q →L[ℂ] Q} (small : ‖X‖ ≤ 1) {v : ℝ} (hv : tr X / Module.finrank ℂ Q = v) : ∑ j, r j * |Populated.shown (E X) (U t (χ j)) - ‖χ j‖ ^ 2 * v| ≤ z := by
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (r0 j)) ((h X).trans (mul_le_of_le_one_right z0 small))
  rw [hv]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, show (‖χ j‖ : ℂ) ^ 2 * (v : ℂ) = ((‖χ j‖ ^ 2 * v : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rfl

end any

section matter
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] [Nontrivial Q] {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {γ : ℝ}

/-- **The chance of `X` is even, or something moves.** The state `Φ` of a closed universe is a mixture of histories `χ j` (`Moving`). If hardly anything about the matter changes in them (`Calm`), then the mean of `X` is nearly `v` in them during the whole time `T`. The histories count with weights `r j`, which are at most the strengths in them of the waves that act on the matter. -/
def Chance (f : κ → ℝ) (s : Finset κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (a : κ → Q →L[ℂ] Q) (X : Q →L[ℂ] Q) (v : ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)) (T δ K : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Populated.Moving f (sizes P) U (does a) N s Φ T δ χ w ρ ∧
    ∀ y, Calm U (fun B : Q →L[ℂ] Q => beside B) χ T y → ∀ r : J → ℝ, (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → (∀ j, ∀ k ∈ s, a k ≠ 0 → r j ≤ ρ j k) → ∀ t, 0 ≤ t → t ≤ T → ∑ j, r j * |Populated.shown (beside X) (U t (χ j)) - ‖χ j‖ ^ 2 * v| ≤ K * (y + δ)

theorem matter_even (ap : Apart f s γ) {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} (whole : Whole (deeds h a s)) {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (behind : Behind P h) {X : Q →L[ℂ] Q} (small : ‖X‖ ≤ 1) {v : ℝ} (hv : tr X / Module.finrank ℂ Q = v) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)),
    (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Chance f s P a X v U N Φ T δ K := by
  obtain ⟨K, K0, all⟩ := universe_even ap h a whole
  refine ⟨K, K0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  refine ⟨T, T0, N₀, fun U N Φ hU one rest big => ?_⟩
  obtain ⟨J, i, χ, w, ρ, mov, even⟩ := all P U N Φ behind hU one rest big
  exact ⟨J, i, χ, w, ρ, mov, fun y calm r r0 r1 rρ t t0 tT => even_shown (mul_nonneg K0 (add_nonneg (calm_pos calm T0.le) δ0.le)) r0 (even y calm r r0 r1 rρ t t0 tT) small hv⟩

end matter

/-- The energy of the atom: `e` for the lower level and `e + ω` for the upper one. -/
noncomputable def energy (e ω : ℝ) : Two →L[ℂ] Two := (e : ℂ) • 1 + (ω : ℂ) • upper

theorem energy_at (e ω : ℝ) (v : Two) (b : Bool) : energy e ω v b = ((e + if b then ω else 0 : ℝ) : ℂ) * v b := by
  rw [energy, ContinuousLinearMap.add_apply, at_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, at_smul, at_smul, upper_at, ContinuousLinearMap.one_apply]
  cases b
  · simp
  · simp; ring

theorem beats_at (e ω t : ℝ) (v : Two) (b : Bool) : Oneatom.beats e ω t v b = turn (-(e + if b then ω else 0) * t) * v b := by
  rw [Oneatom.beats, Stored.swing_at]
  rfl

theorem beats_back (e ω t : ℝ) (v : Two) (b : Bool) : (Oneatom.beats e ω t).symm v b = turn ((e + if b then ω else 0) * t) * v b := by
  have h := beats_at e ω t ((Oneatom.beats e ω t).symm v) b
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← OneTime.turn_add]
  have z : -(e + if b then ω else 0) * t + (e + if b then ω else 0) * t = 0 := by ring
  rw [z, turn_zero, one_mul]

/-- Every state of the atom is a sum of its two levels. -/
theorem split (v : Two) : v = v true • level true + v false • level false := same fun b => by
  rw [at_add, at_smul, at_smul, Evenatom.level_at, Evenatom.level_at]
  cases b <;> simp

/-- `energy e ω` is the energy behind the law of the atom. -/
theorem atom_behind (e ω : ℝ) : Behind (Oneatom.beats e ω) (energy e ω) where
  cont := Oneatom.beats_cont e ω
  self := by
    rw [energy, map_add, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_smul, star_one, ContinuousLinearMap.star_eq_adjoint, upper_sym]
    simp
  moves w t := by
    have one : ∀ (b : Bool) t, HasDerivAt (fun t => ((Oneatom.beats e ω t).symm w b) • level b) (((Complex.I • (Oneatom.beats e ω t).symm (energy e ω w)) b) • level b) t := fun b t => by
      have d := ((Anyroom.turn_moves (e + if b then ω else 0) t).mul_const (w b)).smul_const (level b)
      have f1 : (fun t => ((Oneatom.beats e ω t).symm w b) • level b) = fun t => (turn ((e + if b then ω else 0) * t) * w b) • level b := funext fun t => by rw [beats_back]
      rw [f1]
      refine d.congr_deriv ?_
      rw [at_smul, beats_back, energy_at, smul_eq_mul]
      congr 1
      ring
    rw [show (fun t => (Oneatom.beats e ω t).symm w) = fun t => ((Oneatom.beats e ω t).symm w true) • level true + ((Oneatom.beats e ω t).symm w false) • level false from funext fun t => split _, split (Complex.I • (Oneatom.beats e ω t).symm (energy e ω w))]
    exact (one true t).add (one false t)

attribute [local instance] Evenatom.two_fin

theorem tr_upper : tr upper = 1 := by rw [upper, tr_step, Lawstands.level_inner]; simp

theorem two_levels : (Module.finrank ℂ Two : ℂ) = 2 := by
  have e : (1 : Two →L[ℂ] Two) = Friedmann.step (level true) (level true) + Friedmann.step (level false) (level false) := ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.add_apply, Friedmann.step_at, Friedmann.step_at, Inquanta.level_in, Inquanta.level_in]
    exact split v
  rw [← tr_one, e, Evenmix.tr_add, tr_step, tr_step, Lawstands.level_inner, Lawstands.level_inner]
  norm_num


theorem half_upper : tr upper / Module.finrank ℂ Two = ((1 / 2 : ℝ) : ℂ) := by rw [tr_upper, two_levels]; norm_num

theorem two_more : Nontrivial Two := ⟨level true, 0, fun e => by
  have := congrArg norm e
  rw [Lawstands.level_one, norm_zero] at this
  exact one_ne_zero this⟩

/-- A wave that acts on both levels leaves no part of the atom alone. -/
theorem atom_all {κ : Type*} {s : Finset κ} {l : κ} (hl : l ∈ s) {e ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) {a : κ → Two →L[ℂ] Two} (al : a l = flip b) : Whole (deeds (energy e ω) a s) := fun X com => by
  have h := (com none).1
  have g := (com (some ⟨l, hl⟩)).1
  exact Evenatom.atom_whole w0 b0 (shift h) (by rw [← al]; exact g)

attribute [local instance] two_more

/-- **An atom that does not move in light is up in one half of all cases.** The universe is closed and has a size, light and an atom. The atom acts on the wave `l` with the full interaction `flip b`, and it may act on further waves of `s` in any way. Take *any* state `Φ` of this universe that never changes, if the waves are measured in units of at least `N₀` quanta. It is a mixture of histories. If hardly anything about the atom changes in them, then the chance of the atom to be up is nearly one half in them during the whole time `T`, in the mean over the histories (`Chance`). -/
theorem half {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {γ : ℝ} (ap : Apart f s γ) {l : κ} (hl : l ∈ s) {ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) (e : ℝ) {a : κ → Two →L[ℂ] Two} (al : a l = flip b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (N : κ → ℕ) (Φ : Field κ (Field Unit Two)),
    (Evolves (law f (sizes (Oneatom.beats e ω))) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Chance f s (Oneatom.beats e ω) a upper (1 / 2) U N Φ T δ K :=
  matter_even ap (atom_all hl w0 b0 al) (atom_behind e ω) Inquanta.upper_small half_upper

#print axioms shift
#print axioms even_shown
#print axioms matter_even
#print axioms energy_at
#print axioms beats_at
#print axioms beats_back
#print axioms split
#print axioms atom_behind
#print axioms tr_upper
#print axioms two_levels
#print axioms half_upper
#print axioms two_more
#print axioms atom_all
#print axioms half
end Evenchance
