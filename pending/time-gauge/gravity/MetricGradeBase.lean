import OrderTensorBase
import OrderFamilyWords

/-! # Dilation of the metric alone on actual polynomial waves

The scalar action exactly cancels the scalar change in the pullback.
The metric changes by exp(4t/3). -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

def geo (t : ℝ) : Op := rho t * pre t

theorem geo_eval (t : ℝ) (p : Wave) (z : Q) :
    (geo t p).val z = p.val (rescale (4/3*t) z) := by
  rw [geo,Module.End.mul_apply,rho_eval,pre_at,rescalar_path,←metric_joint,metricPath]

theorem geo_flow : Projection.Flow geo (-1/3) where
  unit := by rw [geo,rho_zero,pre_flow.unit,one_mul]
  add s t := by
    rw [geo,geo,geo,rho_add,pre_flow.add,mul_assoc,←mul_assoc (rho t),rho_pre t s]
    simp only [mul_assoc]
  nonzero := by norm_num

theorem geo_seed : Eigen geo (-1/3) 0 seed := by
  intro t
  apply Subtype.ext
  funext z
  rw [geo_eval,w_smul,seed_apply,seed_apply,char_const,one_mul]

theorem geo_at {n : ℤ} {p : Wave} (h : Eigen geo (-1/3) n p) (t : ℝ) (z : Q) :
    p.val (rescale (4/3*t) z) = character (-1/3) n t * p.val z := by
  rw [←geo_eval,h t,w_smul]

theorem geo_trace {n : ℤ} {p : Wave} (h : Eigen geo (-1/3) n p) (z : Q) :
    (traceDrift (sigma z) p).val z = (3/8:ℂ) * ((-(n:ℂ)/3) * p.val z) := by
  refine (metric_tangent z).eval (by rw [metricPath,mul_zero,rescale_zero])
    (trace_seed _) p ?_
  simp only [metricPath,geo_at h,character]
  convert exp_deriv (-1/3*(n:ℝ)) (p.val z) using 1
  push_cast
  ring

#print axioms geo_eval
#print axioms geo_flow
#print axioms geo_seed
#print axioms geo_at
#print axioms geo_trace
end ADM.Quantum.Response.Order.TensorSeries
