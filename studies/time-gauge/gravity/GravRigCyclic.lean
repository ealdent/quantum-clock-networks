import GravRigReduction

/-! # The averaged image is the cyclic Chern-polynomial module -/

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

open GravStationary (Test physical theta canonical physical_theta)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

private theorem energy_scalar {x y : Weighted} (h : Energy 1 x y) (a : ℂ) :
    Energy 1 (a • x) (a • y) := by
  filter_upwards [h,Lp.coeFn_smul a x,Lp.coeFn_smul a y] with z e b c
  rw [b,c,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e,mul_left_comm]

theorem eta_theta (p : Test u) : Energy 1 (eta u r k p) (eta u r k (theta u p)) := by
  let D := dynamics k
  let x := test u r p
  let y := test u r (theta u p)
  have h : ∀ᵐ t ∂volume, Energy 1 (D.frame.symm x.val t) (D.frame.symm y.val t) := by
    filter_upwards [D.back_ae x.val,D.back_ae y.val,chart_ae (packet u r p),
      chart_ae (packet u r (theta u p)),Rate.exp_ae.mp (Rate.thetaGraph_packet u r p)]
      with t a b c d e
    change chart (packet u r p) t = _ at c
    change chart (packet u r (theta u p)) t = _ at d
    rw [a,b]
    change Energy 1 (rotate _ (chart (packet u r p) t))
      (rotate _ (chart (packet u r (theta u p)) t))
    rw [c,d]
    apply Energy.rotate
    apply energy_scalar
    simpa only [Energy,Complex.ofReal_one,one_mul] using e
  apply (energy_selfadjoint 1 _ _).mpr
  intro a b e
  change ⟪a,∫ t, D.frame.symm y.val t⟫_ℂ = ⟪b,∫ t, D.frame.symm x.val t⟫_ℂ
  rw [← integral_inner (D.back_integrable y),← integral_inner (D.back_integrable x)]
  apply integral_congr_ae
  filter_upwards [h] with t g
  exact g.symmetric e

theorem eta_ext {p q : Test u} (h : ∀ z : ℝ, physical u r z p = physical u r z q) :
    eta u r k p = eta u r k q := by
  have he := (GravStationary.universal_eq_iff u r p q).mpr h
  simp only [eta,LinearMap.comp_apply,test,he]

/-- The cyclic reference is the group average of the actual constant packet. -/
def seed : Weighted := eta u r k (canonical u 1)

private def Section (f : ℂ[X]) : Prop :=
  ∃ p : Test u, (∀ z : ℝ, physical u r z p = C (f.eval (z:ℂ))) ∧
    ∀ᵐ z ∂μ, eta u r k p z = f.eval (z:ℂ) * seed u r k z

private theorem section_one : Section u r k 1 := by
  refine ⟨canonical u 1,fun z => ?_,?_⟩
  · rw [GravStationary.physical_canonical,eval_one,eval_one,map_one]
  filter_upwards with z
  rw [eval_one,one_mul,seed]

private theorem section_step {f : ℂ[X]} (h : Section u r k f) : Section u r k (X*f) := by
  obtain ⟨p,hp,ha⟩ := h
  refine ⟨theta u p,fun z => ?_,?_⟩
  · rw [physical_theta,hp,eval_mul,eval_X,map_mul,C_mul']
  filter_upwards [ha,eta_theta u r k p] with z a e
  rw [e,a,eval_mul,eval_X,Complex.ofReal_one,one_mul,mul_assoc]

private theorem section_poly (f : ℂ[X]) : Section u r k f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,hp,ha⟩ := hf
    obtain ⟨q,hq,hb⟩ := hg
    refine ⟨p+q,fun z => ?_,?_⟩
    · rw [map_add,hp,hq,eval_add,map_add]
    filter_upwards [ha,hb,Lp.coeFn_add (eta u r k p) (eta u r k q)] with z a b c
    rw [map_add,c,Pi.add_apply,a,b,eval_add,add_mul]
  | monomial n a =>
    have h : Section u r k (X^n) := by
      induction n with
      | zero => rw [pow_zero]; exact section_one u r k
      | succ n h => rw [pow_succ']; exact section_step u r k h
    obtain ⟨p,hp,ha⟩ := h
    rw [← C_mul_X_pow_eq_monomial,C_mul']
    refine ⟨a • p,fun z => ?_,?_⟩
    · rw [map_smul,hp,eval_smul,smul_eq_mul,map_mul,C_mul']
    filter_upwards [ha,Lp.coeFn_smul a (eta u r k p)] with z d e
    rw [map_smul,e,Pi.smul_apply,smul_eq_mul,d,eval_smul,smul_eq_mul,mul_assoc]

theorem section_exists (f : ℂ[X]) :
    ∃ p : Test u, (∀ z : ℝ, physical u r z p = C (f.eval (z:ℂ))) ∧
      ∀ᵐ z ∂μ, eta u r k p z = f.eval (z:ℂ) * seed u r k z :=
  section_poly u r k f

theorem eta_normal_form (p : Test u) :
    ∃ h : Test u, ∃ q : ℂ[X],
      (∀ z : ℝ, physical u r z p = physical u r z (constraint u r k h) + C (q.eval (z:ℂ))) ∧
      ∀ᵐ z ∂μ, eta u r k p z = q.eval (z:ℂ) * seed u r k z := by
  obtain ⟨h,q,he⟩ := eliminate u r k p
  obtain ⟨p',hp',ht⟩ := section_poly u r k q
  have hm : eta u r k p = eta u r k (constraint u r k h + p') := by
    apply eta_ext
    intro z
    rw [map_add,hp',he]
  rw [map_add,eta_constraint,zero_add] at hm
  exact ⟨h,q,he,hm.symm ▸ ht⟩

theorem cyclic (y : Weighted) : (∃ p, eta u r k p = y) ↔
    ∃ q : ℂ[X], ∀ᵐ z ∂μ, y z = q.eval (z:ℂ) * seed u r k z := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨_,q,_,h⟩ := eta_normal_form u r k p
    exact ⟨q,h⟩
  rintro ⟨q,hq⟩
  obtain ⟨p,_,hp⟩ := section_poly u r k q
  refine ⟨p,Lp.ext ?_⟩
  filter_upwards [hp,hq] with z a b
  rw [a,b]

#print axioms eta_theta
#print axioms eta_normal_form
#print axioms cyclic
end ADM.Quantum.GravJoint.Rig
