import Formal.ClockDensityWeight

/-!
A single badly aligned phase depresses the entire product.
The parallelogram identity gives a uniform squared penalty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

variable {z : Y → ℂ}

theorem mid_bound {z w : ℂ} (p : ‖z‖ = 1) (q : ‖w‖ = 1) : ‖mid z w‖ ≤ 1 := by
  rw [mid,norm_div,Complex.norm_ofNat]
  have h := norm_add_le w z
  linarith

theorem penalty {z w : ℂ} (p : ‖z‖ = 1) (q : ‖w‖ = 1) :
    ‖mid z w‖^2 = 1 - ‖w-z‖^2/4 := by
  have k := parallelogram_law_with_norm ℂ w z
  rw [p,q] at k
  rw [mid,norm_div,Complex.norm_ofNat]
  linarith

theorem falls (s : ∀ i, ‖z i‖ = 1) (ω : Y → ℝ) (t : ℝ) (j : Y) :
    ‖amplitude ω z t‖^2 ≤ 1 - ‖rotation (ω j) t-z j‖^2/4 := by
  rw [← penalty (s j) (mod_one _ _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  unfold amplitude
  rw [norm_prod,← prod_erase_mul _ _ (mem_univ j)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (prod_le_one (fun i _ => norm_nonneg _) (fun i _ => mid_bound (s i) (mod_one _ _)))

theorem close (s : ∀ i, ‖z i‖ = 1) {δ t : ℝ} (p : 0 < δ)
    {n : ℕ} (j : (1-δ^2/4)^n < ‖amplitude ω z t ^ (2*n)‖) :
    ∀ i, ‖rotation (ω i) t-z i‖ < δ := by
  intro i
  by_contra! d
  have h := falls s ω t i
  rw [norm_pow,pow_mul] at j
  apply (not_le.mpr j)
  exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _

end ClockNetwork.Density
