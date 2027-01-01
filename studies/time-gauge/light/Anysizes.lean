import Wholeworld

/- **Closed universes of every largest size, for every kind of matter with finitely many states.** `Wholeworld.there_are` asks for a mirror of the matter that turns the sign of the mass. This is not needed here (`there_are`). If no state of the matter is left alone both by its energy and by the masses, then the matter changes from mark to mark of the size, by an amount that does not depend on the mass `μ`. -/
namespace Anysizes
open ContinuousLinearMap Openstates
open Sizelife (Closed largest closed_still)
open Onedipole (Apart)
open Exactmarks (Differs)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **There are closed universes with every largest size.** The matter has finitely many independent states, the energy `h`, and its masses act by `μ a d`. Choose any number `M > 0` for the largest size in units of the Compton wavelength and an error `δ`. Then for every small enough mass `μ` there are a constant `R` of radiation and a state `φ` with the whole energy zero and this largest size, up to `δ`. Its mean square of the size is finite, and `G` bounds it in units of the Compton wavelength, for all these masses together. The last part says that the matter changes, if no state is left alone both by `h` and by `d`: with `J` marks for half a round, two answers leave the matter in states that differ by at least `y / (2 J)`. The numbers `y` and `J₀` do not depend on `μ`. -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    ∃ (μ₀ G y : ℝ) (J₀ : ℕ), 0 < μ₀ ∧ 0 < G ∧ 0 < y ∧ ∀ μ, 0 < μ → μ ≤ μ₀ → ∃ (R : ℝ) (φ : ℕ → W) (T : ℝ), Closed R μ h d φ ∧ |μ * largest R - M| ≤ δ ∧ HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T ∧ (μ / √2) ^ 2 * T ≤ G ^ 2 ∧
      (Apart h d → ∀ J : ℕ, J₀ ≤ J → (J : ℝ) ≤ R - 1 / 2 → Differs (R - 1 / 2) J φ y) := by
  have self' : adjoint (-h) = -h := by rw [map_neg, self]
  have sym' : adjoint (-d) = -d := by rw [map_neg, sym]
  obtain ⟨l₀, l00, all⟩ := Anystrength.any_strength (W := W) one_pos self' sym' (half_pos M0) (half_pos (lt_min δ0 (half_pos M0)))
  set B := (M + δ) ^ 2 / 4 + 1 / 2 with hB
  have B0 : 0 < B := by positivity
  set K := 9 * ((‖-h‖ + 1 + ‖d‖ * √B) / 1) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  have change : ∃ (y : ℝ) (J₀ : ℕ), 0 < y ∧ (Apart h d → ∀ (l E : ℝ) (φ : ℕ → W) (J : ℕ), ‖(l : ℂ) • (-d)‖ * √(E / 1 + 1) ≤ ‖d‖ * √B → M / 4 ≤ l * √(E / 1) → Nearnumber.Still 1 (-h) ((l : ℂ) • (-d)) E φ → J₀ ≤ J → (J : ℝ) ≤ E / 1 → Differs (E / 1) J φ y) := by
    by_cases apart : Apart h d
    · have apart' : Apart (-h) (-d) := fun q one ⟨a, ha⟩ ⟨b, hb⟩ => apart q one ⟨-a, by rw [neg_smul, ← ha, ContinuousLinearMap.neg_apply, neg_neg]⟩ ⟨-b, by rw [neg_smul, ← hb, ContinuousLinearMap.neg_apply, neg_neg]⟩
      obtain ⟨y, J₀, y0, -, go⟩ := Exactmarks.every_change (W := W) one_pos (by positivity : 0 ≤ ‖d‖ * √B) (by positivity : 0 < M / 4) self' sym' apart'
      exact ⟨y, J₀, y0, fun _ => go⟩
    · exact ⟨1, 0, one_pos, fun a => absurd a apart⟩
  obtain ⟨y, J₀, y0, change⟩ := change
  have s0 : 0 < √2 := by positivity
  have two : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨min (l₀ * √2) 1, √(B * K + 1), y, J₀, lt_min (by positivity) one_pos, Real.sqrt_pos.mpr (by positivity), y0, fun μ μ0 le => ?_⟩
  have μ1 := le.trans (min_le_right _ _)
  have p : 0 < μ * (√2)⁻¹ := by positivity
  obtain ⟨E, φ, st, near⟩ := all (μ * (√2)⁻¹) p (by rw [← div_eq_mul_inv, div_le_iff₀ s0]; exact le.trans (min_le_left _ _))
  have near1 := near.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have near2 := (abs_le.mp (near.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two))).1
  have strong : M / 4 ≤ μ * (√2)⁻¹ * √(E / 1) := by linarith
  have E0 : 0 < E := by
    have r : 0 < √(E / 1) := pos_of_mul_pos_right (by linarith : 0 < μ * (√2)⁻¹ * √(E / 1)) p.le
    have := Real.sqrt_pos.mp r
    rwa [div_one] at this
  have up : (μ * (√2)⁻¹) ^ 2 * E ≤ ((M + δ) / 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (by linarith [(abs_le.mp near1).2] : μ * (√2)⁻¹ * √(E / 1) ≤ (M + δ) / 2) 2
    rwa [mul_pow, div_one, Real.sq_sqrt E0.le] at this
  have lB : (μ * (√2)⁻¹) ^ 2 * (E / 1 + 1) ≤ B := by
    have one := pow_le_pow_left₀ μ0.le μ1 2
    have e : (μ * (√2)⁻¹) ^ 2 = μ ^ 2 / 2 := by rw [mul_pow, inv_pow, two, div_eq_mul_inv]
    have q : (μ * (√2)⁻¹) ^ 2 ≤ 1 / 2 := by rw [e]; linarith
    rw [div_one, mul_add, mul_one, hB]
    linarith
  have hG : ‖((μ * (√2)⁻¹ : ℝ) : ℂ) • -d‖ * √(E / 1 + 1) ≤ ‖d‖ * √B := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg p.le]
    have : μ * (√2)⁻¹ * √(E / 1 + 1) ≤ √B := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact lB)
    have := mul_le_mul_of_nonneg_left this (norm_nonneg d)
    linarith
  obtain ⟨ms, mb⟩ := near_mean st one_pos E0.le le_rfl hG
  have shift : E + 1 / 2 - 1 / 2 = E := add_sub_cancel_right _ _
  refine ⟨E + 1 / 2, φ, _, (closed_still sym).mpr (by rwa [shift]), ?_, ms.hasSum, ?_, fun apart J hJ hE => ?_⟩
  · have twice : (√2)⁻¹ * 2 = √2 := by rw [inv_mul_eq_iff_eq_mul₀ s0.ne', Real.mul_self_sqrt zero_le_two]
    have e : μ * largest (E + 1 / 2) - M = 2 * (μ * (√2)⁻¹ * √(E / 1) - M / 2) := by
      rw [largest, shift, div_one, Real.sqrt_mul zero_le_two]
      linear_combination -(μ * √E) * twice
    rw [e, abs_mul, abs_two]
    linarith
  · rw [Real.sq_sqrt (by positivity), div_eq_mul_inv]
    calc (μ * (√2)⁻¹) ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 ≤ (μ * (√2)⁻¹) ^ 2 * ((E / 1 + 1) * K) := mul_le_mul_of_nonneg_left mb (sq_nonneg _)
      _ = (μ * (√2)⁻¹) ^ 2 * (E / 1 + 1) * K := by ring
      _ ≤ B * K := mul_le_mul_of_nonneg_right lB K0
      _ ≤ B * K + 1 := by linarith
  · rw [shift] at hE ⊢
    have k := change apart (μ * (√2)⁻¹) E φ J hG strong st hJ (by rwa [div_one])
    rwa [div_one] at k

#print axioms there_are
end Anysizes
