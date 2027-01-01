import MetricGradeBase
import ConformalNormalKinetic
import ScalarScale

/-! # Homogeneity of the normal kinetic term and its volume commutator

The two scalar changes cancel in the half-lapse operator. Recovering
a fixed proper lapse at the evaluation point contributes one additional
factor exp(t). This argument applies to every polynomial wave. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

variable {n : ℤ} {p : Wave}

theorem geo_halfK (r : R) (t : ℝ) (p : Wave) :
    geo t (Half.halfK r p) = ex (-3*t) • Half.halfK r (geo t p) := by
  have hk : rho t (kinetic r (pre t p)) = ex (-2*t) • kinetic r (rho t (pre t p)) :=
    LinearMap.congr_fun (rho_kinetic t r) (pre t p)
  have hh : rho t (Half.halfK r (pre t p)) =
      Half.halfK r (rho t (pre t p)) + (ex (-2*t)-1) • kinetic r (rho t (pre t p)) :=
    LinearMap.congr_fun (rho_halfK t r) (pre t p)
  have e : ex (-3*t) * (ex (-2*t)-1) + (ex (-t) - ex (-3*t)) * ex (-2*t) = 0 := by
    rw [mul_sub,sub_mul,mul_one,ex_add (-t),show -t + -2*t = -3*t by ring]
    ring
  rw [geo,Module.End.mul_apply,Module.End.mul_apply,kinetic_pre,map_add,map_smul,
    map_smul,hk,hh,smul_add,smul_smul,smul_smul,add_assoc,← add_smul,e,zero_smul,add_zero]

theorem halfK_at_sigma (N : R) (p : Wave) (z : Q) :
    (Half.halfK (N * sigma z) p).val z = (gravK N p).val z := by
  rw [Half.halfK_at,show region.read z Half.factor = nu z from rfl,
    mul_assoc,mul_comm (sigma z),nu_sigma,mul_one]

theorem geo_kinetic (N : R) (t : ℝ) (p : Wave) :
    geo t (gravK N p) = ex (-2*t) • gravK N (geo t p) := by
  apply Subtype.ext
  funext z
  have hs : sigma (rescale (4/3*t) z) = Real.exp t • sigma z := by
    change sigma (metricPath z t) = _
    rw [metric_joint]
    exact (fixed_sigma _ _).trans (path_sigma _ _)
  have e := congrArg (fun q : Wave => q.val z)
    (geo_halfK (N * sigma (rescale (4/3*t) z)) t p)
  dsimp only at e
  rw [geo_eval,halfK_at_sigma,w_smul,Half.halfK_at,hs,mul_smul_comm,smul_mul_assoc,
    show region.read z Half.factor = nu z from rfl,mul_assoc N,mul_comm (sigma z),
    nu_sigma,mul_one,Conformal.gravK_smul,LinearMap.smul_apply,w_smul,
    ← mul_assoc,← ex,ex_add,show -3*t+t = -2*t by ring] at e
  rw [geo_eval,w_smul]
  exact e

theorem geo_K (N : R) (h : Eigen geo (-1/3) n p) :
    Eigen geo (-1/3) (n+6) (gravK N p) := by
  intro t
  have e : character (-1/3) 6 t = ex (-2*t) := by
    unfold character
    push_cast
    congr 1
    ring
  rw [geo_kinetic,h t,map_smul,smul_smul,char_add,e,mul_comm]

theorem geo_comm_at (p : Wave) (z : Q) :
    (br (gravK 1) (mult metric.v) p).val z = (traceDrift (sigma z) p).val z := by
  have e (q : Wave) : (Half.halfK (sigma z) q).val z = (gravK 1 q).val z := by
    simpa only [one_mul] using halfK_at_sigma 1 q z
  rw [traceDrift,gravity_comm metric.v volume_geom,br_apply,br_apply,
    Submodule.coe_sub,Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,mult_apply,mult_apply,e,e]

theorem geo_linear (c : ℝ) (h : Eigen geo (-1/3) n p) :
    ((Complex.I*(c:ℂ)) • br (gravK 1) (mult metric.v) : Op) p =
      (Complex.I * (rateH c:ℂ) * (n:ℂ) / 3) • p := by
  apply Subtype.ext
  funext z
  rw [LinearMap.smul_apply,w_smul,geo_comm_at,geo_trace h,w_smul,rateH]
  push_cast
  ring

#print axioms geo_halfK
#print axioms geo_kinetic
#print axioms geo_K
#print axioms geo_comm_at
#print axioms geo_linear
end ADM.Quantum.Response.Order.TensorSeries
