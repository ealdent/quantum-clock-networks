import GowdyVolumeCurrentInterval
import GowdyVolumeCrossing

/-! # Positive Borel crossing density and total flux for regular packets -/
noncomputable section
namespace ADM.Gowdy.VolumeCurrent
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {P C : E →L[ℂ] E}

open VolumeCrossing
variable (A : Model E)

theorem density (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (crossing A c).μ x = volume.withDensity
      (fun b => ENNReal.ofReal (flux A R x z 0 b c)) := by
  apply Measure.ext_of_Ioc
  intro l r hlr
  rw [crossed_between,withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((flux_continuous A R x z 0 c).integrableOn_Ioc (a := l) (b := r))
      (Eventually.of_forall fun t => flux_nonneg A R x z 0 t c),
    ← intervalIntegral.integral_of_le hlr.le,flux_right A 0 l r c hR hz hx hb]
  rfl

theorem has_density (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (crossing A c).μ x ≪ volume := by
  rw [density A c hR hz hx hb]
  exact withDensity_absolutelyContinuous _ _

theorem flux_lintegral (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (∫⁻ t, ENNReal.ofReal (flux A R x z 0 t c)) = ENNReal.ofReal (‖x‖^2) := by
  have h := (crossing A c).μ_univ x
  rw [density A c hR hz hx hb,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

theorem flux_integrable (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    Integrable (fun t => flux A R x z 0 t c) := by
  refine ⟨(flux_continuous A R x z 0 c).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    fun t => flux_nonneg A R x z 0 t c)).mpr
  rw [flux_lintegral A c hR hz hx hb]
  exact ENNReal.ofReal_lt_top

theorem flux_real (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) {S : Set ℝ} (hS : MeasurableSet S) :
    ((crossing A c).μ x).real S = ∫ t in S, flux A R x z 0 t c := by
  rw [measureReal_def,density A c hR hz hx hb,withDensity_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => flux_nonneg A R x z 0 t c)
      (flux_continuous A R x z 0 c).aestronglyMeasurable]

theorem flux_total (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (∫ t, flux A R x z 0 t c) = ‖x‖^2 := by
  rw [← setIntegral_univ,← flux_real A c hR hz hx hb MeasurableSet.univ,
    VolumeSpectral.Family.real_univ]

#print axioms density
#print axioms has_density
#print axioms flux_lintegral
#print axioms flux_integrable
#print axioms flux_real
#print axioms flux_total

end ADM.Gowdy.VolumeCurrent
