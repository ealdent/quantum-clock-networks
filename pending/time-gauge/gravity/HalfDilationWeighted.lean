import HalfDilationChart
import HalfDilationRead

/-! # The scaling group and log-variance measurement on L² of the variance law -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 235000

def evolution (s : ℝ) : Weighted ≃ₗᵢ[ℂ] Weighted := logChart.trans ((U s).trans logChart.symm)

theorem logChart_ae (v : Weighted) : ⇑(logChart v) =ᵐ[volume] pull v := encode_ae v

theorem logChart_evolution (s : ℝ) (v : Weighted) :
    logChart (evolution s v) = U s (logChart v) := logChart.apply_symm_apply _

theorem evolution_ae (s : ℝ) (v : Weighted) :
    ⇑(evolution s v) =ᵐ[μ] fun t => factor s t * v (Real.exp s * t) := by
  apply (exp_ae_eq _ _).mpr
  have he : ⇑(U s (logChart v)) =ᵐ[volume] pull (evolution s v) := by
    rw [← logChart_evolution]
    exact logChart_ae _
  have hk : (fun x => logChart v (x+s)) =ᵐ[volume] fun x => pull v (x+s) := by
    simpa only [sub_neg_eq_add] using Gowdy.Weyl.shift_ae (-s) (logChart_ae v)
  filter_upwards [he.symm.trans ((U_ae _ _).trans hk)] with x hx
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show weight x ≠ 0 from (amp_pos 1 x).ne'))
  rw [pull,pull,weight_add,Real.exp_add,mul_comm (Real.exp x),Complex.ofReal_mul,mul_assoc] at hx
  exact hx

theorem evolution_zero (v : Weighted) : evolution 0 v = v := by
  apply logChart.injective
  rw [logChart_evolution,U_zero]

theorem evolution_add (s r : ℝ) (v : Weighted) :
    evolution s (evolution r v) = evolution (s+r) v := by
  apply logChart.injective
  rw [logChart_evolution,logChart_evolution,U_add,logChart_evolution]

theorem evolution_continuous (v : Weighted) : Continuous (fun s => evolution s v) :=
  logChart.symm.continuous.comp (U_continuous (logChart v))

theorem evolution_generator (p : ℂ[X]) :
    HasDerivAt (fun s => evolution s (WJ p)) (WJ (corrected p)) 0 := by
  change HasDerivAt (fun s => logChart.symm (U s (logChart (WJ p)))) _ _
  rw [logChart_WJ]
  exact (logChart.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (U_generator p)

theorem evolution_symmetric (p q : ℂ[X]) :
    ⟪(-Complex.I) • WJ (corrected p),WJ q⟫_ℂ =
      ⟪WJ p,(-Complex.I) • WJ (corrected q)⟫_ℂ := by
  rw [← logChart.inner_map_map,← logChart.inner_map_map (WJ p),map_smul,map_smul,
    logChart_WJ,logChart_WJ,logChart_WJ,logChart_WJ]
  exact symmetric p q

def logEvent {S : Set ℝ} (hs : MeasurableSet S) : Weighted →L[ℂ] Weighted :=
  logChart.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sharp hs).comp logChart.toContinuousLinearEquiv.toContinuousLinearMap)

theorem logChart_event {S : Set ℝ} (hs : MeasurableSet S) (v : Weighted) :
    logChart (logEvent hs v) = sharp hs (logChart v) := logChart.apply_symm_apply _

theorem logEvent_ae {S : Set ℝ} (hs : MeasurableSet S) (v : Weighted) :
    ⇑(logEvent hs v) =ᵐ[μ] (Real.log ⁻¹' S).indicator ⇑v := by
  apply (exp_ae_eq _ _).mpr
  have he := logChart_ae (logEvent hs v)
  rw [logChart_event] at he
  filter_upwards [he.symm.trans (sharp_ae hs (logChart v)),logChart_ae v] with x hx hv
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show weight x ≠ 0 from (amp_pos 1 x).ne'))
  rw [pull] at hx
  rw [hx]
  by_cases h : x ∈ S <;> simp [h,hv,pull]

theorem logEvent_covariant (s : ℝ) {S : Set ℝ} (hs : MeasurableSet S) (v : Weighted) :
    logEvent hs (evolution s v) =
      evolution s (logEvent (hs.preimage (measurable_id.sub (measurable_const (a:=s)))) v) := by
  apply logChart.injective
  rw [logChart_event,logChart_evolution,sharp_covariant,logChart_evolution,logChart_event]

theorem weighted_probability (s r : ℝ) :
    ‖logEvent (measurableSet_Ioi (a:=r)) (evolution s (WJ 1))‖^2 = Real.exp (-Real.exp (r+s)) := by
  rw [← logChart.norm_map,logChart_event,logChart_evolution,logChart_WJ]
  exact probability s r

#print axioms evolution_ae
#print axioms evolution_add
#print axioms evolution_continuous
#print axioms evolution_generator
#print axioms evolution_symmetric
#print axioms logEvent_ae
#print axioms logEvent_covariant
#print axioms weighted_probability
end ADM.Quantum.HalfFock.Dilation
