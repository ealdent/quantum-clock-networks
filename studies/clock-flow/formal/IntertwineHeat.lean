import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Liouville

/-! The bounded exponential argument for the Fuglede–Putnam theorem. -/
noncomputable section
namespace ClockFlow.Heat
open NormedSpace
variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [CompleteSpace R] {A B T X : R}

abbrev E (z : ℂ) (X : R) := exp ℂ (z • X)

omit [StarRing R] [CStarRing R] [StarModule ℂ R] in
theorem slide (h : T*A = A*B) (z : ℂ) : E z T*A = A*E z B := by
  have m : SemiconjBy A (z • B) (z • T) := by
    unfold SemiconjBy
    rw [mul_smul_comm,smul_mul_assoc,h]
  unfold E
  rw [exp_eq_tsum, ← (expSeries_summable' (𝕂 := ℂ) (z • T)).tsum_mul_right A,
    ← (expSeries_summable' (𝕂 := ℂ) (z • B)).tsum_mul_left A]
  apply tsum_congr
  intro n
  rw [smul_mul_assoc,mul_smul_comm,(m.pow_right n).eq]

omit [StarModule ℂ R] in
theorem skew_exp (s : star X = -X) : exp ℂ X ∈ unitary R := by
  constructor
  · rw [star_exp,s,← exp_add_of_commute (𝕂 := ℂ) (Commute.refl X).neg_left,neg_add_cancel,exp_zero]
  · rw [star_exp,s,← exp_add_of_commute (𝕂 := ℂ) (Commute.refl X).neg_right,add_neg_cancel,exp_zero]

theorem twist (h : Commute (star T) T) (z : ℂ) :
    E z (star T)*E (-(star z)) T ∈ unitary R := by
  unfold E
  rw [← exp_add_of_commute (𝕂 := ℂ) ((h.smul_left _).smul_right _)]
  apply skew_exp
  simp only [star_add,star_smul,star_neg,star_star,neg_smul]
  abel

omit [StarRing R] [CStarRing R] [StarModule ℂ R] in
theorem opposite (T : R) (z : ℂ) : E (-z) T*E z T = 1 := by
  unfold E
  rw [neg_smul,← exp_add_of_commute (𝕂 := ℂ) (Commute.refl _).neg_left, neg_add_cancel,exp_zero]

def test (T A : R) (z : ℂ) := E z (star T) * A * E z (-T)

theorem fixed_norm (h : Commute (star T) T) (m : T*A = A*star T) (z : ℂ) :
    ‖test T A z‖ = ‖A‖ := by
  have k : test T A z =
      E z (star T)*E (-(star z)) T * A * (E (star z) (star T)*E (-z) T) := by
    rw [mul_assoc (E z _),slide m,← mul_assoc (E z _),mul_assoc (E z _ * A),
      ← mul_assoc (E (-(star z)) _),opposite,one_mul]
    simp [test,E]
  have r := twist h (star z)
  rw [star_star] at r
  rw [k,CStarRing.norm_mul_mem_unitary _ r,CStarRing.norm_mem_unitary_mul _ (twist h z)]

end ClockFlow.Heat
