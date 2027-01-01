import SliceAverageBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # A bounded Gaussian average commuting with any strong unitary group -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E}

/-- The unnormalized Gaussian average of an orbit. Its mass is √π. -/
def mollify (U : ℝ → Op E) (x : E) (σ : ℝ) : E :=
  ∫ t : ℝ, (Real.exp (-t^2) : ℂ) • U (σ*t) x

private theorem gauss_integrable : Integrable (fun t : ℝ => Real.exp (-t^2)) volume := by
  simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)

private theorem gauss_integral : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
  simpa only [neg_one_mul,div_one] using (integral_gaussian 1)

omit [CompleteSpace E] in
theorem mollify_continuous_integrand (hu : GroupLaw U) (x : E) (σ : ℝ) :
    Continuous (fun t : ℝ => (Real.exp (-t^2) : ℂ) • U (σ*t) x) :=
  (by fun_prop : Continuous (fun t : ℝ => (Real.exp (-t^2) : ℂ))).smul
    ((hu.avg_orbit_cont x).comp (continuous_const.mul continuous_id))

omit [CompleteSpace E] in
theorem mollify_integrable (hu : GroupLaw U) (x : E) (σ : ℝ) :
    Integrable (fun t : ℝ => (Real.exp (-t^2) : ℂ) • U (σ*t) x) volume := by
  apply (gauss_integrable.mul_const ‖x‖).mono'
    (hu.mollify_continuous_integrand x σ).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hu.avg_orbit_norm]

theorem mollify_zero (hu : GroupLaw U) (x : E) :
    mollify U x 0 = (Real.sqrt Real.pi : ℂ) • x := by
  unfold mollify
  simp only [zero_mul,hu.zero,ContinuousLinearMap.one_apply]
  rw [integral_smul_const,integral_complex_ofReal,gauss_integral]

omit [CompleteSpace E] in
theorem mollify_bound (hu : GroupLaw U) (x : E) (σ : ℝ) :
    ‖mollify U x σ‖ ≤ Real.sqrt Real.pi * ‖x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    hu.avg_orbit_norm]
  rw [integral_mul_const,gauss_integral]

omit [CompleteSpace E] in
theorem mollify_continuous (hu : GroupLaw U) (x : E) : Continuous (mollify U x) := by
  rw [continuous_iff_continuousAt]
  intro σ
  unfold ContinuousAt mollify
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-t^2) * ‖x‖)
    (Eventually.of_forall fun s => (hu.mollify_integrable x s).aestronglyMeasurable) ?_
    (gauss_integrable.mul_const ‖x‖) ?_
  · exact Eventually.of_forall fun s => ae_of_all _ fun t => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        hu.avg_orbit_norm]
  · exact ae_of_all _ fun t => (continuous_const.smul
      ((hu.avg_orbit_cont x).comp (continuous_id.mul continuous_const))).tendsto σ

theorem mollify_tendsto (hu : GroupLaw U) (x : E) :
    Tendsto (mollify U x) (𝓝[>] 0) (𝓝 ((Real.sqrt Real.pi : ℂ) • x)) := by
  rw [← hu.mollify_zero x]
  exact ((hu.mollify_continuous x).tendsto 0).mono_left nhdsWithin_le_nhds

def mollifyCLM (hu : GroupLaw U) (σ : ℝ) : Op E :=
  LinearMap.mkContinuous
    { toFun := fun x => mollify U x σ
      map_add' := by
        intro x y
        simp only [mollify,map_add,smul_add,
          integral_add (hu.mollify_integrable x σ) (hu.mollify_integrable y σ)]
      map_smul' := by
        intro c x
        unfold mollify
        simp_rw [RingHom.id_apply,map_smul,smul_comm _ c]
        rw [integral_smul] }
    (Real.sqrt Real.pi) (fun x => hu.mollify_bound x σ)

omit [CompleteSpace E] in
@[simp] theorem mollifyCLM_apply (hu : GroupLaw U) (σ : ℝ) (x : E) :
    hu.mollifyCLM σ x = mollify U x σ := rfl

theorem mollify_commute (hu : GroupLaw U) (x : E) (σ s : ℝ) :
    U s (mollify U x σ) = mollify U (U s x) σ := by
  unfold mollify
  rw [← (U s).integral_comp_comm (hu.mollify_integrable x σ)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_smul,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    ← hu.add,← hu.add,add_comm]

#print axioms mollify_integrable
#print axioms mollify_continuous
#print axioms mollify_tendsto
#print axioms mollify_bound
#print axioms mollify_commute
end ADM.Slice.GroupLaw
