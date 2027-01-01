import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A common dense set of differentiable vectors by short orbit averages -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 650000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (U : ℝ → E →L[ℂ] E)

def orbitAverage (x : E) (δ : ℝ) : E := δ⁻¹ • (∫ r in (0:ℝ)..δ, U r x)

theorem orbitAverage_tendsto (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (h0 : U 0 = 1) (x : E) :
    Tendsto (orbitAverage U x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun r => U r x) := hu.comp (continuous_id.prodMk continuous_const)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simpa only [zero_add,intervalIntegral.integral_same,sub_zero,h0,
    ContinuousLinearMap.one_apply,orbitAverage] using hd.tendsto_slope_zero_right

theorem orbitAverage_deriv (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (ha : ∀ t s, U (t+s) = U t * U s) (x : E) (δ t : ℝ) :
    HasDerivAt (fun s => U s (orbitAverage U x δ)) (δ⁻¹ • (U (t+δ) x - U t x)) t := by
  let F (r : ℝ) := ∫ v in (0:ℝ)..r, U v x
  have hc : Continuous (fun r => U r x) := hu.comp (continuous_id.prodMk continuous_const)
  have hf (s : ℝ) : HasDerivAt F (U s x) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (s : ℝ) : U s (orbitAverage U x δ) = δ⁻¹ • (F (s+δ) - F s) := by
    unfold F
    rw [orbitAverage,ContinuousLinearMap.map_smul_of_tower,← (U s).intervalIntegral_comp_comm
      (hc.intervalIntegrable 0 δ),
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (s+δ))
        (hc.intervalIntegrable 0 s)]
    simp_rw [← ContinuousLinearMap.mul_apply,← ha]
    rw [intervalIntegral.integral_comp_add_left (fun v => U v x),add_zero]
  have ht := (hf (t+δ)).scomp t ((hasDerivAt_id' t).add_const δ)
  simp only [one_smul,Function.comp_def] at ht
  simp_rw [he]
  exact HasDerivAt.fun_const_smul δ⁻¹ (ht.fun_sub (hf t))

theorem orbit_dense_all (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (h0 : U 0 = 1) (ha : ∀ t s, U (t+s) = U t * U s) :
    Dense {x | ∀ t : ℝ, ∃ w, HasDerivAt (fun s => U s x) w t} := by
  intro x
  apply mem_closure_of_tendsto (orbitAverage_tendsto U hu h0 x)
  exact Eventually.of_forall fun δ t => ⟨_,orbitAverage_deriv U hu ha x δ t⟩

theorem orbit_dense (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (h0 : U 0 = 1) (ha : ∀ t s, U (t+s) = U t * U s) (t : ℝ) :
    Dense {x | ∃ w, HasDerivAt (fun s => U s x) w t} := by
  apply (orbit_dense_all U hu h0 ha).mono
  intro x hx
  exact hx t

#print axioms orbitAverage_tendsto
#print axioms orbitAverage_deriv
#print axioms orbit_dense_all
#print axioms orbit_dense
end ADM.Slice
