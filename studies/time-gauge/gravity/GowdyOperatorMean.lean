import GowdyOperatorFrame
import GowdyOperatorAdd
import GowdyOperatorRepresentation
import GowdyOperatorRate

/-!
# Restore the spatial mean factor from the finite Gowdy metric reconstruction
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

theorem period_eq : period = (Back.period:ℂ) := rfl

theorem period_norm : ‖period‖ = Back.period := by
  rw [period_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold Back.period; positivity)]

theorem period_conj : conj (period⁻¹) = period⁻¹ := by
  rw [period_eq,map_inv₀,Complex.conj_ofReal]

namespace Prescription

variable (A : Prescription)

/-- Divide the integrated tower energy by the spatial circumference.
The independent homogeneous mode is not part of this operator. -/
def metricMean : LinearPMap ℂ (↥fixed) (↥fixed) := period⁻¹ • A.physical

theorem metric_graph (x : fixed × fixed) :
    x ∈ A.metricMean.graph ↔ (x.1,period • x.2) ∈ A.physical.graph := by
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,?_⟩
    change period⁻¹ • A.physical v = x.2 at h
    change A.physical v = period • x.2
    rw [←h,smul_inv_smul₀ period_ne]
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,?_⟩
    change period⁻¹ • A.physical v = x.2
    change A.physical v = period • x.2 at h
    rw [h,inv_smul_smul₀ period_ne]

theorem metric_closed : IsClosed (A.metricMean.graph : Set (fixed × fixed)) := by
  have he : (A.metricMean.graph : Set (fixed × fixed)) =
      (fun x : fixed × fixed => (x.1,period • x.2)) ⁻¹' (A.physical.graph : Set _) :=
    Set.ext A.metric_graph
  rw [he]
  exact A.physical_closed.preimage
    (continuous_fst.prodMk (continuous_const.smul continuous_snd))

theorem metric_dense : Dense (A.metricMean.domain : Set fixed) := A.physical_dense

theorem metric_symmetric (v w : A.metricMean.domain) :
    ⟪v.val,A.metricMean w⟫_ℂ = ⟪A.metricMean v,w.val⟫_ℂ := by
  change ⟪v.val,period⁻¹ • A.physical w⟫_ℂ = ⟪period⁻¹ • A.physical v,w.val⟫_ℂ
  rw [inner_smul_right,inner_smul_left,period_conj,A.physical_symmetric]

end Prescription

def gammaChange (s a t : ℝ) : test →ₗ[ℂ] fixed := period⁻¹ • motion s a t

def gammaVacuum (s a t : ℝ) := period⁻¹ • changeVector s a t

def gammaRate (s a t : ℝ) (x y : test) := period⁻¹ * rate s a t x y

variable {s a b t : ℝ}

theorem gamma_agrees (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    (x.val,gammaChange s a t x) ∈ (accumulated hs ha ht).metricMean.graph := by
  rw [Prescription.metric_graph]
  change (x.val,period • (period⁻¹ • motion s a t x)) ∈ _
  rw [smul_inv_smul₀ period_ne,motion_eq hs ha ht]
  exact (accumulated hs ha ht).evaluate_graph x

theorem gamma_vacuum (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    (accumulated hs ha ht).metricMean
      ⟨Physical.vacuum,(accumulated hs ha ht).vacuum_mem⟩ = gammaVacuum s a t := by
  exact congrArg (fun x => period⁻¹ • x) (accumulated_action hs ha ht)

theorem gamma_expectation (s a t : ℝ) :
    ⟪Physical.vacuum,gammaVacuum s a t⟫_ℂ = period⁻¹ * (2 * (meanChange s a t:ℂ)) := by
  rw [gammaVacuum,inner_smul_right,change_mean]

theorem gamma_variance (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ‖gammaVacuum s a t - ⟪Physical.vacuum,gammaVacuum s a t⟫_ℂ • Physical.vacuum‖^2 =
      4 * pairPower s a t / Back.period^2 := by
  rw [gammaVacuum,inner_smul_right,mul_smul,←smul_sub,norm_smul,mul_pow,
    change_variance hs ha ht,norm_inv,period_norm]
  ring

theorem gamma_add (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    gammaChange s a b + gammaChange s b t = gammaChange s a t := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.add_apply,gammaChange,gammaChange,gammaChange,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,←smul_add,motion_add hs ha hb ht]

theorem gamma_joint (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    ContinuousAt (fun z : ℝ × ℝ => gammaChange s z.1 z.2 x) (a,t) := by
  simp only [gammaChange,LinearMap.smul_apply]
  exact continuousAt_const.smul (motion_joint hs ha ht x)

theorem gamma_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    HasDerivAt (fun u => ⟪x.val,gammaChange s a u y⟫_ℂ) (gammaRate s a t x y) t := by
  simp only [gammaChange,gammaRate,LinearMap.smul_apply,inner_smul_right]
  exact (rate_deriv hs ha ht x y).const_mul _

theorem gamma_representable_iff (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    (∃ v : fixed, ∀ y : test, ⟪y.val,v⟫_ℂ = gammaRate s a t y x) ↔ x = 0 := by
  rw [←rate_representable_iff hs ha ht x]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨period • v,fun y => ?_⟩
    rw [inner_smul_right,hv,gammaRate,mul_inv_cancel_left₀ period_ne]
  · rintro ⟨v,hv⟩
    exact ⟨period⁻¹ • v,fun y => by rw [inner_smul_right,hv,gammaRate]⟩

theorem gamma_not_differentiable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) {x : test}
    (hx : x ≠ 0) : ¬DifferentiableAt ℝ (fun u => gammaChange s a u x) t := by
  intro h
  refine hx ((gamma_representable_iff hs ha ht x).mp ⟨deriv (fun u => gammaChange s a u x) t,
    fun y => ?_⟩)
  exact (((innerSL ℂ y.val).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).unique
    (gamma_deriv hs ha ht y x)

theorem gamma_variance_rate (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => (vacuumVariance s t n / Back.period^2) / n) atTop
      (𝓝 (1/(16 * Real.pi^2 * t^2))) := by
  have h := (variance_rate hs ht).div_const (Back.period^2)
  rw [show (1:ℝ)/(4*t^2) / Back.period^2 = 1/(16 * Real.pi^2 * t^2) by
    unfold Back.period; ring] at h
  exact h.congr' (Eventually.of_forall fun _ => div_right_comm _ _ _)

#print axioms period_eq
#print axioms Prescription.metric_closed
#print axioms Prescription.metric_dense
#print axioms Prescription.metric_symmetric
#print axioms gamma_agrees
#print axioms gamma_vacuum
#print axioms gamma_expectation
#print axioms gamma_variance
#print axioms gamma_add
#print axioms gamma_joint
#print axioms gamma_deriv
#print axioms gamma_representable_iff
#print axioms gamma_not_differentiable
#print axioms gamma_variance_rate
end ADM.Gowdy.Operator
