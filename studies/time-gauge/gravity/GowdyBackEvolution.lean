import GowdyBackPhysical

/-! # Canonical commutators at arbitrary positive areal time

The Wronskian controls the evolved commutator. Neither a unitary
implementer nor an infinite-dimensional domain is used.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
variable {ι : Type*} [DecidableEq ι]

private theorem pair_comm (i j : ι) (a b c e : ℝ) :
    ad (a • q i + b • p i) (c • q j + e • p j) =
      if i = j then (a*e-b*c) • (Complex.I • (1 : Op ι)) else 0 := by
  have h (z w y : Op ι) : ad (a • z + b • w) y = a • ad z y + b • ad w y := by
    simp only [ad_def,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  rw [h,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    weyl.qq,pp,ad_swap (p i),ccr,ccr]
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl]
    module
  · rw [if_neg eq,if_neg (Ne.symm eq),if_neg eq]
    simp

variable (B : Frame ι)

omit [DecidableEq ι] in
theorem qq_time (t : ℝ) (i j : ι) :
    ad (B.position q p t i) (B.position q p t j) = 0 := by
  classical
  rw [Frame.position,Frame.evolve,Frame.evolve,pair_comm]
  split
  · subst j
    rw [mul_comm,sub_self,zero_smul]
  · rfl

omit [DecidableEq ι] in
theorem pp_time (t : ℝ) (i j : ι) :
    ad (B.momentum q p t i) (B.momentum q p t j) = 0 := by
  classical
  rw [Frame.momentum,Frame.evolve,Frame.evolve,pair_comm]
  split
  · subst j
    rw [mul_comm,sub_self,zero_smul]
  · rfl

theorem qp_time {t : ℝ} (ht : 0 < t) (i j : ι) :
    ad (B.position q p t i) (B.momentum q p t j) =
      if i = j then Complex.I • (1 : Op ι) else 0 := by
  rw [Frame.position,Frame.momentum,Frame.evolve,Frame.evolve,pair_comm]
  split
  · subst j
    rw [mul_comm ((mode _ 0 1).q t),mode_det _ ht,one_smul]
  · rfl

omit [DecidableEq ι] in
theorem position_deriv (i : ι) (L : Op ι →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => L (B.position q p u i)) (L (B.velocity q p t i)) t := by
  simp only [Frame.position,Frame.velocity,Frame.evolve,map_add,map_smul,smul_eq_mul]
  exact (((mode _ 1 0).dq ht).mul_const _).add (((mode _ 0 1).dq ht).mul_const _)

omit [DecidableEq ι] in
theorem momentum_deriv (i : ι) (L : Op ι →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => L (B.momentum q p u i))
      (L ((-(B.freq i:ℝ)^2*t) • B.position q p t i)) t := by
  simp only [Frame.position,Frame.momentum,Frame.evolve,map_add,map_smul,smul_eq_mul]
  convert (((mode (B.freq i) 1 0).dp ht).mul_const (L (q i))).add
    (((mode (B.freq i) 0 1).dp ht).mul_const (L (p i))) using 1
  ring

#print axioms qq_time
#print axioms pp_time
#print axioms qp_time
#print axioms position_deriv
#print axioms momentum_deriv
end Polynomial
end ADM.Gowdy.Back
