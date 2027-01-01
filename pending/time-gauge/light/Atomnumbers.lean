import Atomalways
import Evenatom

/- **The change of matter in strong light, with all numbers.** If one wave has the chosen frequency, and its light and the energy of the matter together do at least `m` to every state of the matter, then the smallest change can be written out (`numbers`). For an atom with two levels, which are `ω` apart and act on the wave with the strength `b`, the number `m` is the smaller of `|ω| / 2` and `|b|` (`atom_moves`). -/
namespace Atomnumbers
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed Nothingacts Atomalways

variable {κ : Type*} [Countable κ] {f : κ → ℝ} {s : Finset κ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {γ : ℝ}

omit [Countable κ] [CompleteSpace Q] in
/-- With one wave of the chosen frequency, its force on the matter is its own quantity. -/
theorem force_one (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) (z : κ → ℂ) : force a s f (f i) z = z i • a i := by
  unfold force
  rw [Finset.sum_eq_single i]
  · exact fun k hk ne => absurd (single k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2) ne
  · exact fun no => absurd (Finset.mem_filter.mpr ⟨hi, rfl⟩ : i ∈ s.filter fun k => f k = f i) no

/-- **The smallest change, written out.** Let `m` be a number for which the energy `h` and the light `z • a i` together do at least `m ‖z‖` to every state. Then in every division in which the matter has a state of its own, the greatest change `y` obeys `m · (mean strength of the wave) ≤ d² (y (f i + 4 ‖h‖ + 8 ∑ ‖a k‖) + 2 δ)`, where `d` is the number of levels. -/
theorem numbers [FiniteDimensional ℂ Q] (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {m : ℝ} (least : ∀ q : Q, ‖q‖ = 1 → ∀ z : ℂ, ‖z‖ ≤ 1 → m * ‖z‖ ≤ ‖pushed h q‖ + ‖pushed (z • a i) q‖) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ δ ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
      Inside E → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → Owned f R U E a N s Φ T ε χ w ρ q → ∀ y, Calm U E χ T y →
        m * ∑ j, ρ j i * ‖χ j‖ ^ 2 ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (y * (f i + 4 * ‖h‖ + 8 * ∑ k ∈ s, ‖a k‖) + 2 * δ) := by
  obtain ⟨T, ε, T0, e0, le, all⟩ := own_pushed (W := W) sp h a δ0
  refine ⟨T, ε, T0, e0, le, fun E R U N Φ J _ χ w ρ q hE cont start rate own y calm => ?_⟩
  obtain ⟨one, two⟩ := all E R U N Φ J _ χ w ρ q hE cont start rate own y calm
  have two := (two i hi).1
  have each : ∀ j, m * (ρ j i * ‖χ j‖ ^ 2) ≤ ‖χ j‖ ^ 2 * ‖pushed h (q j)‖ + ‖χ j‖ ^ 2 * ‖pushed (force a s f (f i) fun k => ρ j k * w j k) (q j)‖ := fun j => by
    have size : ‖(ρ j i : ℂ) * w j i‖ = ρ j i := by rw [norm_mul, own.phases, mul_one, Complex.norm_real, Real.norm_of_nonneg (own.strengths j i).1]
    have l := least (q j) (own.unit j) ((ρ j i : ℂ) * w j i) (size.trans_le (own.strengths j i).2)
    rw [size] at l
    rw [force_one a hi single]
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg ‖χ j‖)]
  calc m * ∑ j, ρ j i * ‖χ j‖ ^ 2 = ∑ j, m * (ρ j i * ‖χ j‖ ^ 2) := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => each j
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add one two
    _ = _ := by ring

/-- **An atom in strong light always changes, with all numbers.** The two levels of the atom are `ω` apart, and it acts on the wave `i` with the strength `b`. In every division in which the atom has a state of its own, the greatest change `y` obeys `min (|ω| / 2, |b|) · (mean strength of the wave) ≤ 4 (y (f i + 4 |ω| + 8 ∑ ‖a k‖) + 2 δ)`. -/
theorem atom_moves (sp : Spaced f s γ) (a : κ → Two →L[ℂ] Two) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {ω b : ℝ} (ai : a i = flip b) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ δ ∧ ∀ (E : (Two →L[ℂ] Two) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Two),
      Inside E → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts ((ω : ℂ) • upper) B))) → Owned f R U E a N s Φ T ε χ w ρ q → ∀ y, 0 ≤ y → Calm U E χ T y →
        min (|ω| / 2) |b| * ∑ j, ρ j i * ‖χ j‖ ^ 2 ≤ 4 * (y * (f i + 4 * |ω| + 8 * ∑ k ∈ s, ‖a k‖) + 2 * δ) := by
  have fin := Evenatom.two_fin
  obtain ⟨T, ε, T0, e0, le, all⟩ := numbers (W := W) sp ((ω : ℂ) • upper) a hi single (m := min (|ω| / 2) |b|) (fun q one z z1 => by
    rw [ai]
    refine le_trans (le_min ?_ ?_) (atom_hit one ω b z)
    · exact (mul_le_mul (min_le_left _ _) z1 (norm_nonneg z) (by positivity)).trans_eq (mul_one _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)).trans_eq (mul_comm _ _)) δ0
  refine ⟨T, ε, T0, e0, le, fun E R U N Φ J _ χ w ρ q hE cont start rate own y y0 calm => ?_⟩
  have h := all E R U N Φ J _ χ w ρ q hE cont start rate own y calm
  have two : Module.finrank ℂ Two = 2 := by exact_mod_cast Evenchance.two_levels
  have d : (Module.finrank ℂ Two : ℝ) ^ 2 = 4 := by rw [two]; norm_num
  rw [d] at h
  have small := mul_le_mul_of_nonneg_left (energy_small ω) y0
  linarith

#print axioms force_one
#print axioms numbers
#print axioms atom_moves
end Atomnumbers
