import GravRigPolynomial

/-! # What survives the additional constraint on the test quotient -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open GravStationary (Test physical canonical theta conjugate conjugate_at detector_fixed)
open HalfFock.Dilation (corrected corrected_apply euler_apply)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

theorem amplitude_ext {p q : Test u} (h : ∀ z : ℝ, physical u r z p = physical u r z q) :
    amplitude u r k p = amplitude u r k q := by
  apply unique_amplitude u r k
  filter_upwards [amplitude_ae u r k p,amplitude_ae u r k q] with z a b
  rw [← a,← b,eta_ext u r k h]

theorem amplitude_unit : amplitude u r k (canonical u 1) = 1 := by
  apply unique_amplitude u r k
  filter_upwards [amplitude_ae u r k (canonical u 1)] with z e
  rw [← e,eval_one,one_mul,seed]

theorem amplitude_constraint (p : Test u) : amplitude u r k (constraint u r k p) = 0 := by
  rw [← LinearMap.mem_ker,amplitude_kernel,← eta_kernel,LinearMap.mem_ker,eta_constraint]

theorem amplitude_rate (p : Test u) :
    amplitude u r k (conjugate u r p) = -((k:ℂ) • (X * amplitude u r k p)) := by
  have h := amplitude_constraint u r k p
  rw [constraint_apply,map_add,map_smul,amplitude_theta] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem coefficient_ne : coefficient ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) (neg_ne_zero.mpr Complex.I_ne_zero)

private theorem corrected_succ (f : ℂ[X]) : corrected (X*f) = X * corrected f + X*f := by
  rw [corrected_apply,corrected_apply,euler_apply,euler_apply,derivative_mul,derivative_X,
    one_mul,← C_mul',← C_mul']
  ring

private abbrev T := GravStationary.detector u r

theorem commutator (p : Test u) :
    amplitude u r k (constraint u r k (T u r p)) =
      amplitude u r k (T u r (constraint u r k p)) +
      coefficient • amplitude u r k (T u r p) := by
  rw [← map_smul,← map_add]
  apply amplitude_ext
  intro z
  simp only [T,constraint_apply,map_add,map_smul,GravStationary.physical_theta,
    conjugate_at,detector_fixed,corrected_succ,smul_add,mul_smul_comm]
  abel

private theorem variance_not_null :
    amplitude u r k (T u r (canonical u 1)) ≠ 0 := by
  intro h
  have he : amplitude u r k (conjugate u r (canonical u 1)) =
      coefficient • ((1/2:ℂ) • (amplitude u r k (canonical u 1) -
        amplitude u r k (T u r (canonical u 1)))) := by
    have ee : amplitude u r k (conjugate u r (canonical u 1)) =
        amplitude u r k (coefficient • ((1/2:ℂ) •
          (canonical u 1 - T u r (canonical u 1)))) := by
      apply amplitude_ext
      intro z
      rw [conjugate_at,map_smul,map_smul]
      rw [map_sub (physical u r z) (canonical u 1) (T u r (canonical u 1))]
      rw [T,detector_fixed,GravStationary.physical_canonical,eval_one,corrected_apply,
        euler_apply,derivative_one,mul_zero,zero_add,mul_one,mul_one]
    rw [ee,map_smul,map_smul]
    exact congrArg (fun f : ℂ[X] => coefficient • ((1/2:ℂ) • f))
      (map_sub (amplitude u r k) (canonical u 1) (T u r (canonical u 1)))
  rw [amplitude_rate,amplitude_unit,h,sub_zero,mul_one] at he
  have e := congrArg (fun f : ℂ[X] => f.eval 0) he
  simp only [eval_neg,eval_smul,eval_X,eval_one,mul_zero,neg_zero,smul_eq_mul,mul_one] at e
  exact mul_ne_zero coefficient_ne (by norm_num : (1/2:ℂ) ≠ 0) e.symm

/-- The original sharp variance multiplier is no longer well defined
on the new test quotient. The clock-labelled observables use transport. -/
theorem variance_obstruction :
    ∃ p : Test u, eta u r k p = 0 ∧
      eta u r k (GravStationary.detector u r p) ≠ 0 := by
  refine ⟨constraint u r k (canonical u 1),eta_constraint u r k _,?_⟩
  intro h
  have e := commutator u r k (canonical u 1)
  have g : amplitude u r k (T u r (constraint u r k (canonical u 1))) = 0 := by
    rw [← LinearMap.mem_ker,amplitude_kernel,← eta_kernel,LinearMap.mem_ker]
    exact h
  rw [amplitude_constraint,g,zero_add] at e
  exact smul_ne_zero coefficient_ne (variance_not_null u r k) e.symm

#print axioms amplitude_unit
#print axioms amplitude_rate
#print axioms variance_obstruction
end ADM.Quantum.GravJoint.Rig
