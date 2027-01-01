import DiffJetProjection

/-! # The two-shear residual and its exact nonzero leading coefficient -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

namespace Sharp

theorem first_cut (a : ℝ) (z : Point) : cut 4 (lift (first (-a))) 0 z 2 = z 2 := by
  apply cut_last (lift_at _ _ _) z
  intro i hi
  simp [lift_first]

theorem inverse_cut (a b : ℝ) (z : Point) :
    cut 4 (lift (compose (first (-a)) (second (-b)))) 0 z 2 = z 2 := by
  apply cut_last (lift_at _ _ _) z
  intro i hi
  let r := fun t : ℝ => Real.sin (t * z 0)^4 * Real.sin (t * z 1)
  have hr : ContDiffAt ℝ i r 0 := by unfold r; fun_prop
  have hl : ContDiffAt ℝ i (fun t : ℝ => t * z 2) 0 := by fun_prop
  have hp : ContDiffAt ℝ i (fun t : ℝ => (-b)*r t) 0 := contDiffAt_const.mul hr
  simp only [reverse_last,Pi.smul_apply,smul_eq_mul]
  change iteratedDeriv i ((fun t : ℝ => t*z 2) + (fun t => (-b)*r t)) 0 = _
  rw [iteratedDeriv_add hl hp,iteratedDeriv_const_mul hr,
    show iteratedDeriv i r 0 = 0 from mixed_lower (by omega) _ _,mul_zero,add_zero]

theorem linear_eight (z : Point) :
    iteratedDeriv 8 (fun t : ℝ => (t • z) 2) 0 = 0 := by
  have h := coordinate_line (u := id) (n := 8) contDiffAt_id z
  rw [id_higher (by decide)] at h
  exact h.symm

theorem first_axis (a : ℝ) (z : Point) :
    axis 4 8 (lift (first a)) (lift (first (-a))) 0 z 2 = 0 := by
  rw [axis_last (lift_at _ _ _) (first_zero _) (first_cut _)]
  simp only [lift_first,show (2:Fin 3) ≠ 1 from by decide,if_false,add_zero]
  exact linear_eight z

theorem composed_axis (a b : ℝ) (i : Fin 3) :
    axis 4 8 (lift (compose (second b) (first a))) (lift (compose (first (-a)) (second (-b))))
      0 (TorusSpace.axis i) 2 = if i = 0 then b * ((8:ℕ).factorial * a) else 0 := by
  rw [axis_last (lift_at _ _ _) (compose_zero _ _) (inverse_cut _ _)]
  by_cases hi : i = 0
  · subst i
    simp only [forward_last,Pi.smul_apply,smul_eq_mul,TorusSpace.axis,
      show (0:Fin 3) ≠ 2 from by decide,show (0:Fin 3) ≠ 1 from by decide,
      if_false,if_true,mul_zero,mul_one,zero_add]
    have h : ContDiffAt ℝ 8 (fun t : ℝ => Real.sin t ^ 4 *
        Real.sin (a * Real.sin t ^ 4)) 0 := by fun_prop
    rw [iteratedDeriv_const_mul h,mixed_eighth]
  · have he (t : ℝ) : lift (compose (second b) (first a)) (t • TorusSpace.axis i) 2 =
        (t • TorusSpace.axis i) 2 := by
      rw [forward_last]
      simp [TorusSpace.axis,hi]
    simp_rw [he,if_neg hi]
    exact linear_eight _

theorem first_coordinate (a : ℝ) : coordinate (first a) 0 2 = 0 := by
  rw [(first_inverse a).coordinate,Pi.add_apply,mean_first,sum_apply]
  simp [first_axis]

theorem composed_coordinate (a b : ℝ) :
    coordinate (compose (second b) (first a)) 0 2 = b * ((8:ℕ).factorial * a) := by
  rw [((first_inverse a).compose (second_inverse b)).coordinate,Pi.add_apply,mean_second_first,
    sum_apply,zero_add]
  simp [composed_axis]

#print axioms inverse_cut
#print axioms composed_axis
#print axioms first_coordinate
#print axioms composed_coordinate
end Sharp
end Three
end ADM.DiffJet
