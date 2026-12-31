import SliceContinuousDominanceOrder

/-! # A two-term positive expression with a right quadratic weight -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

variable {S : Op E}

/-- The middle inequality is stronger than bounding U alone. It will
control the coefficient of A without paying the quadratic gap twice. -/
theorem endpoints (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (hu : Pos U) (hv : Pos V) (he : S = U*A^2+V) :
    ‖U‖ ≤ ‖S‖/a^2 ∧ ‖A*U*A‖ ≤ ‖S‖ ∧ ‖V‖ ≤ ‖S‖/a := by
  have left (x : E) : (⟪(A^2) x,U x⟫_ℂ).re ≤ ‖S‖ * ‖x‖^2 := by
    have ht := inner_le S x x
    have e : (⟪x,(U*A^2) x⟫_ℂ).re = (⟪(A^2) x,U x⟫_ℂ).re := by
      have e' : ⟪U x,(A^2) x⟫_ℂ = ⟪x,(U*A^2) x⟫_ℂ := hu.self.isSymmetric _ _
      rw [← e',← inner_conj_symm,Complex.conj_re]
    have hx : S x = (U*A^2) x + V x := by rw [he,ContinuousLinearMap.add_apply]
    rw [hx,inner_add_right,Complex.add_re,e,← sq] at ht
    exact (le_add_of_nonneg_right (hv.nonneg _)).trans ht
  have point (x : E) : ‖x‖ ≤ ‖A x‖/a :=
    (le_div_iff₀' h₀).mpr (norm_lower h₁ ha hs x)
  refine ⟨?_,?_,?_⟩
  · apply cancel h₀ h₁ ha hs hu (by positivity)
    intro x
    calc
      _ ≤ ‖S‖ * ‖x‖^2 := left x
      _ ≤ ‖S‖ * (‖A x‖/a)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (point x) 2) (norm_nonneg _)
      _ = _ := by rw [div_pow]; ring
  · apply cancel h₀ h₁ ha hs (hu.sandwich ha) (norm_nonneg _)
    intro x
    have e : ⟪A ((A^2) x),U (A x)⟫_ℂ =
        ⟪(A^2) x,(A*U*A) x⟫_ℂ := ha.isSymmetric _ _
    have e' : A ((A^2) x) = (A^2) (A x) := by rw [pow_two]; rfl
    rw [← e,e']
    exact left (A x)
  · apply cancel h₀ h₁ ha hs hv (by positivity)
    intro x
    have ht := inner_le S ((A^2) x) x
    have hx : S x = U ((A^2) x) + V x := by rw [he]; rfl
    rw [hx,inner_add_right,Complex.add_re] at ht
    have hq : ‖(A^2) x‖ ≤ ‖A x‖ := by
      rw [pow_two,ContinuousLinearMap.mul_apply]
      exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_upper h₀ ha hs))
    calc
      _ ≤ ‖S‖ * (‖(A^2) x‖ * ‖x‖) := (le_add_of_nonneg_left (hu.nonneg _)).trans ht
      _ ≤ ‖S‖ * (‖A x‖ * (‖A x‖/a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hq (point x) (norm_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring

#print axioms endpoints
end ADM.Slice.Dominance
