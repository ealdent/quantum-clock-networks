import GravRigRead
import GravRigDensity

/-! # What changing k preserves, and what distinguishes it -/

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

variable (k l : ℝ)

theorem rephase_action (a : ℝ) (v : Space) :
    action l a (twist (l-k) v) = twist (l-k) (action k a v) := by
  obtain ⟨x,rfl⟩ := (twist k).surjective v
  rw [twist_add,sub_add_cancel,action_twist,action_twist,twist_add,sub_add_cancel]

theorem rephase_log {S : Set ℝ} (hs : MeasurableSet S) (v : Space) :
    Rate.logEvent hs (twist (l-k) v) = twist (l-k) (Rate.logEvent hs v) := by
  apply Lp.ext
  filter_upwards [Rate.logEvent_ae hs (twist (l-k) v),twist_ae (l-k) (Rate.logEvent hs v),
    twist_ae (l-k) v,Rate.logEvent_ae hs v] with t a b c d
  by_cases h : Real.log t ∈ S <;> simp [a,b,c,d,h]

theorem rephase_theta {S : Set ℝ} (hs : MeasurableSet S) (v : Space) :
    Rate.thetaEvent hs (twist (l-k) v) = twist (l-k) (Rate.thetaEvent hs v) := by
  apply Lp.ext
  filter_upwards [Rate.thetaEvent_eval hs (twist (l-k) v),
    twist_ae (l-k) (Rate.thetaEvent hs v),twist_ae (l-k) v,
    Rate.thetaEvent_eval hs v] with t a b c d
  rw [b]
  apply Lp.ext
  filter_upwards [a,d,rotate_ae ((l-k)*clock t) (Rate.thetaEvent hs v t),
    rotate_ae ((l-k)*clock t) (v t)] with z e f g h
  rw [e,c,g,f]
  by_cases hz : z ∈ S <;> simp [h,hz]

def rephaseTest (x : Domain) : Domain :=
  ⟨(dynamics l).frame ((dynamics k).frame.symm x.val),
    (dynamics l).frame_mem ((dynamics k).back_mem x.property)⟩

theorem rephaseTest_val (x : Domain) :
    (rephaseTest k l x).val = chart (twist (l-k) (chart.symm x.val)) := by
  obtain ⟨v,hv⟩ := (twist k).surjective (chart.symm x.val)
  have hx : x.val = chart (twist k v) := by rw [hv,LinearIsometryEquiv.apply_symm_apply]
  change (dynamics l).frame ((dynamics k).frame.symm x.val) = _
  rw [hx,LinearIsometryEquiv.symm_apply_apply,twist_add,sub_add_cancel,
    ← frame_twist,← frame_twist,LinearIsometryEquiv.symm_apply_apply]

theorem rephase_average (x : Domain) :
    (dynamics l).average (rephaseTest k l x) = (dynamics k).average x := by
  change (∫ s, (dynamics l).frame.symm
    ((dynamics l).frame ((dynamics k).frame.symm x.val)) s) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

def identifyAtZero : Physical k ≃ₗᵢ[ℂ] Physical l :=
  (dynamics k).identify.trans (dynamics l).identify.symm

theorem identify_class (x : Domain) :
    identifyAtZero k l ((dynamics k).classOf x) =
      (dynamics l).classOf (rephaseTest k l x) := by
  apply (dynamics l).identify.injective
  rw [identifyAtZero,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  exact (rephase_average k l x).symm

theorem identify_read (τ : ℝ) (x : Physical k) :
    read l τ (identifyAtZero k l x) = rotate ((l-k)*τ) (read k τ x) := by
  rw [read_apply,read_apply,identifyAtZero,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,rotate_add,sub_mul,sub_add_cancel]

/-- With the coherent references and initial gravitational amplitude
fixed, the signed rate is determined at any calibrated nonzero reading. -/
theorem calibrated_rate {τ : ℝ} (ht : τ ≠ 0)
    (h₀ : ‖detector k τ 0 (flat k)‖^2 = ‖detector l τ 0 (flat l)‖^2)
    (h₁ : ‖detector k τ 1 (flat k)‖^2 = ‖detector l τ 1 (flat l)‖^2) : k = l := by
  apply mul_right_cancel₀ ht
  rw [← signed_readout k τ,h₀,h₁,signed_readout]

variable (u : Interaction) (r : Stationary.Critical u)

def reduced : GravStationary.Test u →ₗ[ℂ] Physical k :=
  (dynamics k).classOf.comp (test u r)

theorem reduced_identify (p : GravStationary.Test u) :
    (dynamics k).identify (reduced k u r p) = eta u r k p :=
  (dynamics k).coord_classOf (test u r p)

theorem reduced_dense : DenseRange (reduced k u r) := by
  have h := (dynamics k).identify.symm.surjective.denseRange.comp (eta_dense u r k)
    (dynamics k).identify.symm.continuous
  have e : (dynamics k).identify.symm ∘ (eta u r k) = reduced k u r := by
    funext p
    rw [Function.comp_apply,← reduced_identify,LinearIsometryEquiv.symm_apply_apply]
  rwa [e] at h

#print axioms rephase_action
#print axioms rephase_log
#print axioms rephase_theta
#print axioms identify_class
#print axioms identify_read
#print axioms calibrated_rate
#print axioms reduced_dense
end ADM.Quantum.GravJoint.Rig
