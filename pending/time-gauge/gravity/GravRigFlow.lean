import GravRigPackets

/-! # The added translation group and its exact averaged matrix coefficients -/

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

/-- The group parameter and history coordinate here are log T.
The calibrated clock advances by a/(3/2) in a log shift a. -/
def dynamics (k : ℝ) : Dynamics Weighted where
  U a b := rotate (k * ((b-a)/(3/2)))
  self a v := by rw [sub_self,zero_div,mul_zero,rotate_zero]
  comp a b d v := by rw [rotate_add]; congr 2; ring
  joint := by
    have hf : Continuous (fun z : ℝ × ℝ × Weighted =>
        (z.2.2,k * ((z.2.1-z.1)/(3/2)))) := by fun_prop
    have h := rotate_joint.comp hf
    exact h

def action (k a : ℝ) : Space ≃ₗᵢ[ℂ] Space :=
  chart.trans (((dynamics k).W a).trans chart.symm)

theorem chart_action (k a : ℝ) (v : Space) :
    chart (action k a v) = (dynamics k).W a (chart v) := chart.apply_symm_apply ((dynamics k).W a (chart v))

theorem action_zero (k : ℝ) (v : Space) : action k 0 v = v :=
  chart.injective ((chart_action k 0 v).trans ((dynamics k).W_zero _))

theorem action_add (k a b : ℝ) (v : Space) :
    action k (a+b) v = action k a (action k b v) := by
  apply chart.injective
  rw [chart_action,chart_action,chart_action,Dynamics.W_add]

theorem action_continuous (k : ℝ) (v : Space) : Continuous (fun a => action k a v) :=
  by
    have h : Continuous (fun a : ℝ => (a,chart v)) := continuous_id.prodMk continuous_const
    have e := chart.symm.continuous.comp ((dynamics k).W_joint.comp h)
    exact e

theorem frame_twist (k : ℝ) (v : Space) :
    (dynamics k).frame (chart v) = chart (twist k v) := by
  apply Lp.ext
  filter_upwards [chart_ae (twist k v),(dynamics k).frame_ae (chart v),
    chart_ae v,Rate.exp_ae.mp (twist_ae k v)] with x a b c d
  rw [a,b,c,d,map_smul]
  simp [dynamics,clock]

theorem action_twist (k a : ℝ) (v : Space) :
    action k a (twist k v) = twist k (Rate.scale (-a) v) := by
  apply chart.injective
  rw [chart_action,← frame_twist,← frame_twist,Dynamics.W_apply,
    LinearIsometryEquiv.symm_apply_apply,chart_scale,neg_neg]

theorem action_formula (k a : ℝ) (v : Space) :
    ⇑(action k a v) =ᵐ[μ] fun t =>
      rotate (k * (a/(3/2))) (Rate.scale (-a) v t) := by
  apply Rate.exp_ae.mpr
  filter_upwards [chart_ae (action k a v),chart_ae (Rate.scale (-a) v),
    (dynamics k).W_ae a (chart v),shift_ae a (chart v)] with x h e d l
  rw [chart_action,d] at h
  rw [chart_scale,neg_neg,l] at e
  rw [e,map_smul] at h
  have hd : (dynamics k).U (x-a) x = rotate (k * (a/(3/2))) := by
    change rotate (k * ((x-(x-a))/(3/2))) = _
    rw [sub_sub_cancel]
  rw [hd] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (amp_pos 1 x).ne') h.symm

variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

def eta : GravStationary.Test u →ₗ[ℂ] Weighted := (dynamics k).average.comp (test u r)

theorem eta_formula (p : GravStationary.Test u) :
    eta u r k p = ∫ x : ℝ,
      rotate (k * (-x/(3/2))) ((weight x:ℂ) • packet u r p (Real.exp x)) := by
  rw [eta,LinearMap.comp_apply,Dynamics.average_apply,test_val]
  apply integral_congr_ae
  filter_upwards [chart_ae (packet u r p)] with x h
  simp only [dynamics,zero_sub,h]

theorem overlap (p q : GravStationary.Test u) (a : ℝ) :
    ⟪packet u r p,action k a (packet u r q)⟫_ℂ =
      ⟪(test u r p).val,(dynamics k).W a (test u r q).val⟫_ℂ := by
  rw [← chart.inner_map_map,chart_action,test_val,test_val]

theorem overlap_integrable (p q : GravStationary.Test u) :
    Integrable (fun a : ℝ => ⟪packet u r p,action k a (packet u r q)⟫_ℂ) := by
  simp_rw [overlap]
  exact (dynamics k).group_integrable _ _

theorem group_average (p q : GravStationary.Test u) :
    (∫ a : ℝ, ⟪packet u r p,action k a (packet u r q)⟫_ℂ) =
      ⟪eta u r k p,eta u r k q⟫_ℂ := by
  simp_rw [overlap]
  exact (dynamics k).group_average _ _

theorem eta_joint : GravStationary.Joint u r (eta u r k) := by
  apply (GravStationary.constraints_le u r _).mp
  intro p hp
  rw [← test_kernel,LinearMap.mem_ker] at hp
  rw [LinearMap.mem_ker,eta,LinearMap.comp_apply,hp,map_zero]

#print axioms action_formula
#print axioms action_twist
#print axioms overlap_integrable
#print axioms group_average
#print axioms eta_joint
end ADM.Quantum.GravJoint.Rig
