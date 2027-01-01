import GowdyBackPhysical

/-! # Sign and normalization of the polynomial constraint -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
open MvPolynomial

variable {α : Type*} [Fintype α] (K : Cutoff α)

theorem angular_R : R K.frame =
    ∑ i, (K.k i:ℝ) • (q (some (i,true)) * d (some (i,false)) -
                       q (some (i,false)) * d (some (i,true))) := by
  rw [R,K.frame.ordered weyl,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Frame.rotate,Cutoff.frame,Cutoff.partner,Equiv.coe_fn_mk,Cutoff.swap,Cutoff.weight,
    zero_smul,zero_mul,zero_add,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,smul_mul_assoc]
  module

theorem angular_J : J K.frame =
    ∑ i, (K.k i:ℝ) • (q (some (i,true)) * p (some (i,false)) -
                       q (some (i,false)) * p (some (i,true))) := by
  rw [J_eq,angular_R,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (-Complex.I) (K.k i:ℝ),smul_sub,p,p,mul_smul_comm,mul_smul_comm]

theorem angular_apply (a : Domain (Index α)) :
    R K.frame a = ∑ i, (K.k i:ℝ) •
      (X (some (i,true)) * pderiv (some (i,false)) a -
       X (some (i,false)) * pderiv (some (i,true)) a) := by
  simp only [angular_R,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.mul_apply,q_apply,d_apply]

#print axioms angular_R
#print axioms angular_J
#print axioms angular_apply
end Polynomial
end ADM.Gowdy.Back
