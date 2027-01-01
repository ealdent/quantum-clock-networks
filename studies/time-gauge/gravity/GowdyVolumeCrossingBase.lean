import GowdyVolumeFlow
import GowdyVolumeSpectral

/-! # Projections for a volume threshold transported to one physical slice -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

/-- Heisenberg projection of the volume event G > c at log area b.
The state x uses signed-momentum data at the reference b=0. -/
def passed (c b : ℝ) : Kin E →L[ℂ] Kin E :=
  (slice A b).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((right c).comp (slice A b).toLinearIsometry.toContinuousLinearMap)

theorem passed_apply (c b : ℝ) (x : Kin E) :
    passed A c b x = (slice A b).symm (right c (slice A b x)) := rfl

theorem slice_passed (c b : ℝ) (x : Kin E) :
    slice A b (passed A c b x) = right c (slice A b x) :=
  (slice A b).apply_symm_apply _

theorem passed_norm (c b : ℝ) (x : Kin E) :
    ‖passed A c b x‖ = ‖right c (slice A b x)‖ := (slice A b).symm.norm_map _

theorem passed_idem (c b : ℝ) (x : Kin E) :
    passed A c b (passed A c b x) = passed A c b x := by
  apply (slice A b).injective
  rw [slice_passed,slice_passed]
  exact ArealWindow.event_idem _ _

theorem passed_self (c b : ℝ) : IsSelfAdjoint (passed A c b) := by
  suffices h : ContinuousLinearMap.adjoint (passed A c b) = passed A c b from h
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [← (slice A b).inner_map_map (passed A c b x) y,
    ← (slice A b).inner_map_map x (passed A c b y),slice_passed,slice_passed]
  exact ArealWindow.event_inner _ _ _

theorem slice_back (b : ℝ) (x : Kin E) :
    (slice A b).symm x = (history A).U b 0 (ArealFourier.fourier.symm x) := by
  apply (slice A b).injective
  rw [LinearIsometryEquiv.apply_symm_apply,slice_apply,(history A).comp,(history A).self,
    LinearIsometryEquiv.apply_symm_apply]

theorem slice_continuous (x : Kin E) : Continuous (fun b => slice A b x) := by
  have hc : Continuous (fun b : ℝ => ((0:ℝ),b,x)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have ht := (history A).joint.comp hc
  have h := (ArealFourier.fourier (E := E)).continuous.comp ht
  simp_rw [slice_apply]
  exact h

theorem passed_continuous (c : ℝ) (x : Kin E) :
    Continuous (fun b => passed A c b x) := by
  simp_rw [passed_apply,slice_back]
  have h := ArealFourier.fourier.symm.continuous.comp
    ((right c).continuous.comp (slice_continuous A x))
  have hc := (history A).joint.comp (continuous_id.prodMk
    ((continuous_const (y := (0:ℝ))).prodMk h))
  exact hc

#print axioms passed
#print axioms passed_apply
#print axioms slice_passed
#print axioms passed_norm
#print axioms passed_idem
#print axioms passed_self
#print axioms slice_back
#print axioms slice_continuous
#print axioms passed_continuous

end ADM.Gowdy.VolumeCrossing
