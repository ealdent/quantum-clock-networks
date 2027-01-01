import GravRigKernel

/-! # The exact reduced polynomial space and its gravitational observable -/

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

open GravStationary (Test theta constraints)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

private theorem repr_exists (p : Test u) :
    ∃ q : ℂ[X], ∀ᵐ z ∂μ, eta u r k p z = q.eval (z:ℂ) * seed u r k z :=
  (cyclic u r k _).mp ⟨p,rfl⟩

def amplitude : Test u →ₗ[ℂ] ℂ[X] where
  toFun p := (repr_exists u r k p).choose
  map_add' p q := by
    apply unique_amplitude u r k
    filter_upwards [(repr_exists u r k p).choose_spec,(repr_exists u r k q).choose_spec,
      (repr_exists u r k (p+q)).choose_spec,Lp.coeFn_add (eta u r k p) (eta u r k q)]
      with z a b e d
    rw [← e,map_add,d,Pi.add_apply,a,b,eval_add,add_mul]
  map_smul' c p := by
    apply unique_amplitude u r k
    filter_upwards [(repr_exists u r k p).choose_spec,(repr_exists u r k (c • p)).choose_spec,
      Lp.coeFn_smul c (eta u r k p)] with z a b d
    rw [← b,map_smul,d,Pi.smul_apply,smul_eq_mul,a,eval_smul,smul_eq_mul,RingHom.id_apply,mul_assoc]

theorem amplitude_ae (p : Test u) :
    ∀ᵐ z ∂μ, eta u r k p z = (amplitude u r k p).eval (z:ℂ) * seed u r k z :=
  (repr_exists u r k p).choose_spec

theorem amplitude_surjective : Function.Surjective (amplitude u r k) := by
  intro q
  obtain ⟨p,_,hp⟩ := section_exists u r k q
  refine ⟨p,unique_amplitude u r k ?_⟩
  filter_upwards [hp,amplitude_ae u r k p] with z a b
  exact b.symm.trans a

theorem amplitude_theta (p : Test u) :
    amplitude u r k (theta u p) = X * amplitude u r k p := by
  apply unique_amplitude u r k
  filter_upwards [amplitude_ae u r k p,amplitude_ae u r k (theta u p),eta_theta u r k p]
    with z a b e
  rw [← b,e,a,Complex.ofReal_one,one_mul,eval_mul,eval_X,mul_assoc]

theorem amplitude_kernel :
    LinearMap.ker (amplitude u r k) = constraints u r ⊔ LinearMap.range (constraint u r k) := by
  rw [← eta_kernel]
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [amplitude_ae u r k p,Lp.coeFn_zero ℂ 2 μ] with z a b
    rw [a,h,eval_zero,zero_mul,b,Pi.zero_apply]
  · intro h
    apply unique_amplitude u r k
    filter_upwards [amplitude_ae u r k p,Lp.coeFn_zero ℂ 2 μ] with z a b
    rw [← a,h,eval_zero,zero_mul,b,Pi.zero_apply]

private def induced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : E →ₗ[ℂ] ℂ[X]) (h : Function.Surjective F) :
    (E ⧸ LinearMap.ker F) ≃ₗ[ℂ] ℂ[X] := F.quotKerEquivOfSurjective h

/-- Vector-space quotient. The denominator is identified by amplitude_kernel
with the original constraint span plus the range of the added equation. -/
def polynomialQuotient := induced (E := Test u)
  (amplitude u r k) (amplitude_surjective u r k)

theorem rigging_weight (p q : Test u) :
    (∫ a : ℝ, ⟪packet u r p,action k a (packet u r q)⟫_ℂ) =
      ∫ z : ℝ, conj ((amplitude u r k p).eval (z:ℂ)) *
        (amplitude u r k q).eval (z:ℂ) * (‖seed u r k z‖:ℂ)^2 ∂μ := by
  rw [group_average,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [amplitude_ae u r k p,amplitude_ae u r k q] with z a b
  rw [a,b,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  change _ * (_ * (‖seed u r k z‖:ℂ)^2) = _
  ring

#print axioms polynomialQuotient
#print axioms amplitude_theta
#print axioms rigging_weight
end ADM.Quantum.GravJoint.Rig
