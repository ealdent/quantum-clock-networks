import OrderEuler
import HJHomogeneous

/-! # Volume momentum acts diagonally after separating the two dilations -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

theorem unit_trace (z : Q) (a : L) :
    region.calculus.value z (Conformal.Z (Half.lapse (sigma z)) a) =
      2 * (scaleAt (ofLabel a)).val z := by
  have e : region.atPoint z (Conformal.field (Half.lapse (sigma z))) =
      (2:ℝ) • metricDilation.X z := by
    rw [Conformal.read_field,lapse_unit,mul_one,dilation_X]
    funext j
    cases j
    · exact (show (2:ℝ) • (0:R) = 0 from smul_zero _).symm
    · simp only [pack,Pi.smul_apply,two_smul]
  rw [scaleAt,directionAt_eval,momentumAt_label]
  change avg (region.read z _) = 2 * pairing (region.mom z a) (metricDilation.X z)
  rw [Conformal.avg_Z,e,map_smul,smul_eq_mul]

def metricPath (z : Q) (t : ℝ) := rescale (4/3*t) z

theorem metric_tangent (z : Q) :
    TangentAction (metricPath z) z (3/8) (traceDrift (sigma z)) := by
  intro a
  have e := (dilation_deriv (ofLabel a) 0 z).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_mul (4/3)) (by rw [mul_zero])
  rw [rescale_zero,mul_one] at e
  refine ⟨_,e.ofReal_comp,fun p => ?_⟩
  rw [trace_action,LinearMap.smul_apply,w_smul,mult_apply,unit_trace]
  push_cast
  ring

theorem metric_joint (z : Q) (t : ℝ) : metricPath z t = rescalar t (path z t) := by
  apply Subtype.ext
  funext j
  cases j
  · change phi z = Real.exp t • phi (path z t)
    rw [path_phi,smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  · rfl

theorem exp_deriv (x : ℝ) (v : ℂ) : HasDerivAt (fun t => ex (x*t)*v) ((x:ℂ)*v) 0 := by
  have e := (((hasDerivAt_id' (0:ℝ)).const_mul x).exp.ofReal_comp).mul_const v
  simpa only [mul_zero,Real.exp_zero,mul_one,one_mul] using e

variable {n l : ℤ} {p : Wave}

theorem Joint.metric (h : Joint n l p) (z : Q) :
    (traceDrift (sigma z) p).val z =
      (3/8:ℂ) * (((l:ℂ) - (n:ℂ)/3) * p.val z) := by
  refine (metric_tangent z).eval (by rw [metricPath,mul_zero,rescale_zero])
    (trace_seed _) p ?_
  have e (t : ℝ) : p.val (metricPath z t) = ex (((l:ℝ) - n/3)*t)*p.val z := by
    rw [metric_joint,←rho_eval,←pre_at,h.2 t,map_smul,h.1 t,w_smul,w_smul,
      character,character,←mul_assoc,ex_add]
    congr 2
    ring
  simp only [e]
  simpa only [Complex.ofReal_sub,Complex.ofReal_intCast,Complex.ofReal_div,
    Complex.ofReal_ofNat] using exp_deriv ((l:ℝ)-n/3) (p.val z)

#print axioms unit_trace
#print axioms metric_tangent
#print axioms Joint.metric
end Order

end ADM.Quantum.Response
