import SliceContinuousPartitionRoot
import SlicePairBase

/-! # Quadratic bounds for positive operators and the test spectrum -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

structure Pos (A : Op E) : Prop where
  self : IsSelfAdjoint A
  nonneg : ∀ x, 0 ≤ (⟪x,A x⟫_ℂ).re

theorem Pos.add (hA : Pos A) (hB : Pos B) : Pos (A+B) where
  self := hA.self.add hB.self
  nonneg x := by
    rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    exact add_nonneg (hA.nonneg _) (hB.nonneg _)

theorem Pos.sandwich (hA : Pos A) (hB : IsSelfAdjoint B) : Pos (B*A*B) where
  self := by
    rw [IsSelfAdjoint,star_mul,star_mul,hB.star_eq,hA.self.star_eq,mul_assoc]
  nonneg x := by
    have e : ⟪B x,A (B x)⟫_ℂ = ⟪x,(B*A*B) x⟫_ℂ := hB.isSymmetric _ _
    rw [← e]
    exact hA.nonneg _

theorem Pos.norm_le (hA : Pos A) (hb : 0 ≤ b)
    (h : ∀ x, (⟪x,A x⟫_ℂ).re ≤ b * ‖x‖^2) : ‖A‖ ≤ b := by
  obtain ⟨B,_,_,he,hn⟩ := Partition.square_root hA.self hA.nonneg
  have hl : ‖B‖ ≤ Real.sqrt b := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he,mul_pow,Real.sq_sqrt hb]
    exact h x
  refine hn.trans ((pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (Real.sq_sqrt hb))

omit [CompleteSpace E] in
theorem inner_le (A : Op E) (x y : E) :
    (⟪x,A y⟫_ℂ).re ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)

theorem Pos.left_le (hA : Pos A) (hB : Pos B) : ‖A‖ ≤ ‖A+B‖ := by
  apply hA.norm_le (norm_nonneg _)
  intro x
  have h := inner_le (A+B) x x
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,← sq] at h
  exact (le_add_of_nonneg_right (hB.nonneg _)).trans h

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (Op E) where

theorem square_spec (h₀ : 0 < a) (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a 1) :
    spectrum ℝ (A^2) ⊆ Icc (a^2) 1 := by
  rw [← cfc_pow_id (R:=ℝ) A 2 ha,cfc_map_spectrum _ _ ha (by fun_prop)]
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨hl,hu⟩ := hs ht
  exact ⟨pow_le_pow_left₀ h₀.le hl _,pow_le_one₀ (h₀.le.trans hl) hu⟩

theorem norm_upper (h₀ : 0 < a) (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a 1) :
    ‖A‖ ≤ 1 := by
  rw [← cfc_id' ℝ A ha]
  apply norm_cfc_le zero_le_one
  intro t ht
  obtain ⟨hl,hu⟩ := hs ht
  simpa only [Real.norm_of_nonneg (h₀.le.trans hl)] using hu

theorem norm_lower (h₁ : a ≤ 1) (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a 1)
    (x : E) : a * ‖x‖ ≤ ‖A x‖ := by
  have hn : ‖1-A‖ ≤ 1-a := by
    have he : cfc (fun t : ℝ => 1-t) A = 1-A := by
      rw [cfc_sub _ _ A (by fun_prop) (by fun_prop),cfc_const_one ℝ A ha,cfc_id' ℝ A ha]
    rw [← he]
    apply norm_cfc_le (sub_nonneg.mpr h₁)
    intro t ht
    obtain ⟨hl,hu⟩ := hs ht
    change ‖1-t‖ ≤ 1-a
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_sub le_rfl hl
  have hv := ((1-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at hv
  linarith only [hv,norm_sub_norm_le x (A x)]

#print axioms Pos.sandwich
#print axioms Pos.norm_le
#print axioms Pos.left_le
#print axioms square_spec
#print axioms norm_upper
#print axioms norm_lower
end ADM.Slice.Dominance
