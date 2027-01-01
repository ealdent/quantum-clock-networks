import GravJointRatePVM
import GravJointRateDetector
import GravJointRateRead

/-! # Operational separation, no phase return and empty point spectrum -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


theorem tail_congr {v w : Space} (h : ∀ᵐ t ∂μ, ‖v t‖ = ‖w t‖) : tail v = tail w := by
  funext b
  rw [tail,tail,logEvent_norm_sq,logEvent_norm_sq]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  by_cases e : b < Real.log t <;> simp [ht,e]

/-- Equality of all log-variance threshold statistics at two distinct
parameters forces the initial joint state to vanish. -/
theorem equal_tails_zero (v : Space) {s t : ℝ} (hst : s ≠ t)
    (h : tail (evolve s v) = tail (evolve t v)) : v = 0 := by
  apply periodic_tail_zero v (d:= (3/2)*s-(3/2)*t) (by
    intro e
    exact hst (mul_left_cancel₀ (by norm_num : (3/2:ℝ) ≠ 0) (sub_eq_zero.mp e)))
  intro x
  have k := congrFun h (x-(3/2)*t)
  rw [tail_evolve,tail_evolve,sub_add_cancel] at k
  rw [show x + ((3/2)*s-(3/2)*t) = x-(3/2)*t+(3/2)*s by ring,k]

theorem distinguish {v : Space} (hv : v ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    ∃ b, tail (evolve s v) b ≠ tail (evolve t v) b := by
  by_contra! h
  exact hv (equal_tails_zero v hst (funext h))

/-- This covers all fibre-norm preserving changes, even ones depending
on the variance. The log-variance marginal still separates the states. -/
theorem no_fibre_return (v : Space) {s t : ℝ} (hst : s ≠ t)
    (h : ∀ᵐ x ∂μ, ‖evolve s v x‖ = ‖evolve t v x‖) : v = 0 :=
  equal_tails_zero v hst (tail_congr h)

theorem no_phase_return (v : Space) {s t : ℝ} (hst : s ≠ t)
    (phase : ℝ → ℝ → ℂ) (hp : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, ‖phase x z‖ = 1)
    (h : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, evolve s v x z = phase x z * evolve t v x z) :
    v = 0 := by
  apply no_fibre_return v hst
  filter_upwards [hp,h] with x a b
  apply norm_eq_of_norm
  filter_upwards [a,b] with z e d
  rw [d,norm_mul,e,one_mul]

theorem no_phase_invariant (v : Space) {s : ℝ} (hs : s ≠ 0)
    (phase : ℝ → ℂ) (hp : ∀ᵐ z ∂μ, ‖phase z‖ = 1)
    (h : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, evolve s v x z = phase z * v x z) :
    v = 0 := by
  apply no_phase_return v hs (fun _ z => phase z) (Eventually.of_forall fun _ => hp)
  simpa only [evolve_zero] using h

theorem no_ray_return (v : Space) {s : ℝ} (hs : s ≠ 0) (c : ℂ)
    (h : c • evolve s v = v) : v = 0 := by
  by_contra hv
  have hc : ‖c‖ = 1 := by
    have he := congrArg norm h
    rw [norm_smul,LinearIsometryEquiv.norm_map] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (he.trans (one_mul _).symm)
  apply hv
  apply equal_tails_zero v hs
  rw [evolve_zero]
  funext b
  have e := congrArg (fun w => tail w b) h
  simpa only [tail,map_smul,norm_smul,hc,one_mul] using e

/-- An eigenvector with any complex eigenvalue would give a ray return.
Thus the Hilbert-space point spectrum is empty. -/
theorem no_eigenvector (u : Interaction) (r : Stationary.Critical u)
    (v : Space) (z : ℂ) (h : (v,z • v) ∈ graph u r) : v = 0 := by
  let a := Complex.I * z
  have e (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.exp (-((s:ℂ)*a)) • evolve s v) 0 t := by
    have hd := trajectory (graph_derivative u r h) t
    have d := ((((hasDerivAt_id' t).ofReal_comp.mul_const a).neg).cexp).smul hd
    apply d.congr_deriv
    rw [map_smul,map_smul,smul_smul,smul_smul,← add_smul]
    simp [a,mul_assoc]
  have he := is_const_of_deriv_eq_zero (fun t => (e t).differentiableAt) (fun t => (e t).deriv) 1 0
  rw [Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_smul,evolve_zero] at he
  exact no_ray_return v one_ne_zero _ he

#print axioms equal_tails_zero
#print axioms distinguish
#print axioms no_fibre_return
#print axioms no_phase_return
#print axioms no_phase_invariant
#print axioms no_ray_return
#print axioms no_eigenvector
#print axioms scale_ae
#print axioms joint_continuous
#print axioms packet_derivative
#print axioms conjugate_preserves
#print axioms graph_domain_dense
#print axioms graph_unique
#print axioms shifted_surjective
#print axioms generator_iff
#print axioms graph_independent
#print axioms thetaGraph_packet
#print axioms varianceGraph_packet
#print axioms thetaGraph_evolve
#print axioms varianceGraph_evolve
#print axioms logEvent_evolve
#print axioms logEvent_countable
#print axioms thetaEvent_countable
#print axioms readout
#print axioms selfadjoint
#print axioms thetaEvent_generator
end ADM.Quantum.GravJoint.Rate
