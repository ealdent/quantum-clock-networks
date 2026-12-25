import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/- A measured array of m response differences approximates δ I. A
   low-dimensional explanation must miss one entry by at least δ/m.
   No preferred direction or coordinate order is needed. -/
namespace HiddenRecord
open Finset
variable {I W : Type} [Fintype I] [DecidableEq I] [AddCommGroup W]
  [Module ℝ W] [Module.Finite ℝ W]

theorem separation (a : I → W) (f : I → W →ₗ[ℝ] ℝ) (ε δ : ℝ)
    (bound : ∀ i j, |(if i = j then δ else 0) - f i (a j)| ≤ ε)
    (small : Module.finrank ℝ W < Fintype.card I) :
    δ ≤ (Fintype.card I : ℝ) * ε := by
  by_contra! gap
  have independent : LinearIndependent ℝ a := by
    apply Fintype.linearIndependent_iff.2
    intro c h j
    by_contra hj
    obtain ⟨i, _, best⟩ := exists_max_image (univ : Finset I) (fun k => |c k|)
      ⟨j,mem_univ _⟩
    have hp : 0 < |c i| := lt_of_lt_of_le (abs_pos.mpr hj) (best j (mem_univ _))
    have zero : ∑ k, c k * f i (a k) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (f i) h
    have eq : ∑ k, c k * ((if i = k then δ else 0) - f i (a k)) = c i * δ := by
      simp only [mul_sub, sum_sub_distrib, zero, sub_zero, mul_ite, mul_zero]
      simp
    have z : |c i| * δ ≤ (Fintype.card I : ℝ) * ε * |c i| := by
      calc
        _ ≤ |c i| * |δ| := mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
        _ = |∑ k, c k * ((if i = k then δ else 0) - f i (a k))| := by
          rw [eq, abs_mul]
        _ ≤ ∑ k, |c k * ((if i = k then δ else 0) - f i (a k))| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : I, |c i| * ε := by
          apply sum_le_sum
          intro k hk
          rw [abs_mul]
          exact mul_le_mul (best k hk) (bound i k) (abs_nonneg _) hp.le
        _ = _ := by simp; ring
    exact (not_lt_of_ge z) (by rw [mul_comm |c i|]; exact mul_lt_mul_of_pos_right gap hp)
  exact (not_le.mpr small) independent.fintype_card_le_finrank

/-- Combine an experimental uncertainty with the two preparation changes
    from suppressing the clock coherences. -/
theorem hidden (a : I → W) (f : I → W →ₗ[ℝ] ℝ) (u v u' v' : I → I → ℝ)
    (ξ F δ : ℝ)
    (data : ∀ i j, |(if i = j then δ else 0) - (u i j - v i j)| ≤ ξ)
    (plus : ∀ i j, |u i j - u' i j| ≤ F)
    (minus : ∀ i j, |v i j - v' i j| ≤ F)
    (model : ∀ i j, u' i j - v' i j = f i (a j))
    (small : Module.finrank ℝ W < Fintype.card I) :
    δ ≤ (Fintype.card I : ℝ) * (ξ + 2 * F) := by
  refine separation a f _ _ ?_ small
  intro i j
  rw [←model i j]
  have h := abs_le.mp (data i j)
  have g := abs_le.mp (plus i j)
  have k := abs_le.mp (minus i j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms separation
#print axioms hidden
end HiddenRecord
