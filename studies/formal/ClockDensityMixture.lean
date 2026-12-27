import Formal.ClockDensityOrder

/-!
Include a finite list of prescribed times in one normalized marker
POVM by uniformly mixing translates of an anchored rule. This sets
no sequence of measurements in motion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

variable {A I : Type} [Fintype A] {E : I → ℝ} {a : ℝ} {n : ℕ} [NeZero n]

open FiniteDial

theorem total_mix (R : Rule E a A) :
    ∑ z : Fin n × A, (n:ℝ)⁻¹*R.prob z.2 = 1 := by
  have u : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Fintype.sum_prod_type]
  simp [← mul_sum,R.total,u]

omit [NeZero n] in
theorem zero_mix (R : Rule E a A) (τ : Fin n → ℝ) (i j : I) (d : i ≠ j) :
    ∑ z : Fin n × A, (↑((n:ℝ)⁻¹*R.prob z.2):ℂ) *
      rotation (a*(E i-E j)) (R.time z.2+τ z.1) = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro k _
  simp only [Complex.ofReal_mul,mul_assoc,← mul_sum,R.translated_zero (τ k) i j d,mul_zero]

def mixture (R : Rule E a A) (τ : Fin n → ℝ) : Rule E a (Fin n × A) where
  time z := R.time z.2 + τ z.1
  prob z := (n:ℝ)⁻¹ * R.prob z.2
  positive z := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) (R.positive z.2)
  total := total_mix R
  zero := zero_mix R τ

theorem landing (R : Rule E a A) (τ : Fin n → ℝ) (k : A) (q : R.time k = 0)
    (g : 1/745 ≤ R.prob k) (i : Fin n) :
    (mixture R τ).time (i,k) = τ i ∧
    1/(745*(n:ℝ)) ≤ (mixture R τ).prob (i,k) := by
  refine ⟨by simp [mixture,q],?_⟩
  change 1/(745*(n:ℝ)) ≤ (n:ℝ)⁻¹ * R.prob k
  rw [one_div,mul_inv_rev]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using g) (by positivity)

end ClockNetwork.Density
