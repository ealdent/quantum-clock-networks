import WeightLabels
import HJOperator
import HJTilt

/-! # The unit lapse volume commutator counts metric dilation -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000

def traceOp := br (gravK 1) (mult metric.v)

theorem trace_cross {a : L} {d : ℝ} (h : Eigen a d) :
    br traceOp (mult a) = ((d:ℂ)/2) • mult a := by
  have t : mult (γ 1 metric.v a) = ((-1/4:ℂ)*(d:ℂ)) • mult a := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    have e := trace_pair (ofLabel a)
    unfold Eigen at h
    rw [volume,pairAt_label,h,smul_smul] at e
    have he : region.calculus.value z (γ 1 metric.v a) =
        (-1/4:ℝ)*d*region.calculus.value z a := congrFun (congrArg Subtype.val e) z
    rw [mult_apply,he,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,mult_apply]
    push_cast
    ring
  rw [traceOp,gravK_double,show (normal (.const 0) 0 1).N = γ 1 from rfl,t,smul_smul]
  congr 1
  ring

theorem trace_start : traceOp seed = 0 := gravK_mul 1 _

theorem trace_atom {a : L} {d : ℝ} (h : Eigen a d) :
    traceOp (atom a) = ((d:ℂ)/2) • atom a := by
  have e := LinearMap.congr_fun (trace_cross h) seed
  rwa [br_apply,trace_start,map_zero,sub_zero,LinearMap.smul_apply,mult_seed] at e

theorem trace_square {a : L} {d : ℝ} (h : Eigen a d) :
    traceOp (mult a (atom a)) = (d:ℂ) • mult a (atom a) := by
  have e := LinearMap.congr_fun (trace_cross h) (atom a)
  rw [br_apply,trace_atom h,map_smul,LinearMap.smul_apply,sub_eq_iff_eq_add,← add_smul] at e
  rwa [show (d:ℂ)/2 + d/2 = d by ring] at e

theorem density_weight : Eigen metric.v (3/2) := by
  simpa only [smeared_one] using volume_eigen 1

theorem volume_cube : gravK 1 (mult metric.v (mult metric.v (atom metric.v))) =
    (9/4:ℂ) • mult metric.v (atom metric.v) := by
  have a := trace_atom density_weight
  have s := trace_square density_weight
  rw [traceOp,br_apply,gravK_atom,map_zero,sub_zero] at a
  rw [traceOp,br_apply,a,map_smul,sub_eq_iff_eq_add,← add_smul] at s
  rw [s]
  norm_num

#print axioms trace_cross
#print axioms trace_start
#print axioms trace_atom
#print axioms trace_square
#print axioms density_weight
#print axioms volume_cube
end ADM.Quantum.Weight
