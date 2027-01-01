import OrderFamilyVacuumAction
import ExpandingFourthChern
import ExpandingReading

/-! # Exact Chern symmetry at leading order

All these commutators are at leading order or concern the dilation and
spatial actions. The full normal operator has an additional kinetic response. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

local notation "CS" => ADM.Quantum.Chern.label

theorem theta_pre (P : Polynomial ℂ) (t : ℝ) :
    pre t * thetaAction P = thetaAction P * pre t := by
  have h (z : Q) : v₀ (path z t) CS = v₀ z CS := by
    have e (y : Q) : v₀ (rescale (4/3*t) y) CS = v₀ y CS := by
      simpa only [zero_mul,Real.exp_zero,one_mul,ofLabel_eval] using
        finite_weight (4/3*t) y (a := ofLabel CS) (r := 0) Chern.weight_zero
    rw [path,e]
    exact Fourth.metric_chern z (Real.exp (-t) • phi z)
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext z
  rw [Module.End.mul_apply,Module.End.mul_apply,pre_at,theta_at,theta_at,pre_at,h]

theorem theta_rho (P : Polynomial ℂ) (s : ℝ) :
    rho s * thetaAction P = thetaAction P * rho s := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext z
  rw [Module.End.mul_apply,Module.End.mul_apply,rho_eval,theta_at,theta_at,rho_eval,
    rescalar,Fourth.metric_chern]

theorem theta_D (P : Polynomial ℂ) (X : Vec R) :
    D X * thetaAction P = thetaAction P * D X := by
  apply theta_comm
  apply sub_eq_zero.mp
  change br (D X) (mult CS) = 0
  rw [D_mul,← M_label,Chern.tangent_zero,map_zero,smul_zero]

theorem theta_limit (P : Polynomial ℂ) (c m : ℝ) (r : R) :
    limitNormal c m r * thetaAction P = thetaAction P * limitNormal c m r := by
  apply theta_comm
  apply sub_eq_zero.mp
  change br (limitNormal c m r) (mult CS) = 0
  rw [clock_action _ _ _ Fourth.metric_chern,← M_label,Fourth.chern_conformal,
    map_zero,smul_zero]

theorem theta_joint (P : Polynomial ℂ) {n l : ℤ} {w : Wave} (h : Joint n l w) :
    Joint n l (thetaAction P w) :=
  ⟨h.1.comm (theta_pre P),h.2.comm (theta_rho P)⟩

theorem theta_spatial (P : Polynomial ℂ) {w : Wave} (h : Spatial w) :
    Spatial (thetaAction P w) := by
  intro X
  rw [← Module.End.mul_apply,theta_D,Module.End.mul_apply,h X,map_zero]

theorem ground_poly (B : Theory) (P : Polynomial ℂ) :
    Holds (ground B) 2 (constantWave (Chern.liftPolynomial P).val) := by
  rw [← theta_seed]
  refine ground_of B (theta_joint P seed_joint) (theta_spatial P (fun X => D_seed X)) ?_
  intro r
  rw [← Module.End.mul_apply,theta_limit,Module.End.mul_apply,vacuum,map_zero]

theorem ground_poly_eq_iff (B : Theory) (P Q : Polynomial ℂ) :
    constantWave (Chern.liftPolynomial P).val - constantWave (Chern.liftPolynomial Q).val ∈
      (ground B).null ↔ P = Q := by
  rw [ground_null_iff,Pi.sub_apply,sub_eq_zero]
  constructor
  · intro h
    have e : Chern.liftPolynomial P = Chern.liftPolynomial Q := Subtype.ext h
    simpa only [Chern.polynomial_lift] using congrArg Chern.polynomial e
  · rintro rfl
    rfl

#print axioms ground_poly_eq_iff
#print axioms theta_pre
#print axioms theta_rho
#print axioms theta_D
#print axioms theta_limit
#print axioms ground_poly

end ADM.Quantum.Response.Order.Family
