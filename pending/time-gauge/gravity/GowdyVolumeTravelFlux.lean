import GowdyVolumeEscapeBand

/-! # Total current on one log-area slice

The integral over the full volume coordinate equals the base flow
term plus the expectation of the lifted interaction on the reciprocal
packet. This identity uses the full signed Fourier transform. -/

noncomputable section
namespace ADM.Gowdy.VolumeTravel
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {R a b l r t H : ℝ}

theorem trace_square (hx : Band R x) :
    (∫ q : ℝ, ‖T R q x‖^2) = ‖x‖^2 := by
  have h := VolumeTrace.probability MeasurableSet.univ hx
  rw [ArealWindow.event_univ,LinearIsometryEquiv.norm_map,setIntegral_univ] at h
  exact h.symm

theorem trace_pair (hx : Band R x) (hz : Band R z) (C : E →L[ℂ] E) :
    (∫ q : ℝ, ⟪T R q x,C (T R q z)⟫_ℂ) = ⟪x,Lift C z⟫_ℂ := by
  have h := VolumeTrace.coefficient MeasurableSet.univ hx hz C
  rw [ArealWindow.event_univ,ArealWindow.event_univ,setIntegral_univ] at h
  change ⟪fourier x,Lift C (fourier z)⟫_ℂ = _ at h
  rw [lift_fourier,LinearIsometryEquiv.inner_map_map] at h
  exact h.symm

theorem current_integrable (C : E →L[ℂ] E) (hx : Band R x) (hz : Band R z) :
    Integrable (fun q : ℝ => current C R q x z) :=
  ((T_integrable_sq hx).const_mul (3/4:ℝ)).add (T_integrable_pair hz hz C).re

theorem current_integral (C : E →L[ℂ] E) (hx : Band R x) (hz : Band R z) :
    (∫ q : ℝ, current C R q x z) = 3/4 * ‖x‖^2 + (⟪z,Lift C z⟫_ℂ).re := by
  have hi := T_integrable_pair hz hz C
  have hr : Integrable (fun q : ℝ => (⟪T R q z,C (T R q z)⟫_ℂ).re) := hi.re
  have he : (∫ q : ℝ, (⟪T R q z,C (T R q z)⟫_ℂ).re) =
      (∫ q : ℝ, ⟪T R q z,C (T R q z)⟫_ℂ).re := integral_re hi
  unfold current
  rw [integral_add ((T_integrable_sq hx).const_mul _) hr,integral_const_mul,
    trace_square hx,he,trace_pair hz hz C]

variable (A : Model E)

def energy (z : Kin E) (t : ℝ) : ℝ :=
  (⟪(history A).U 0 t z,Lift (A.C t) ((history A).U 0 t z)⟫_ℂ).re

theorem total (t : ℝ) (hx : Band R x) (hb : Band R z) :
    (∫ q : ℝ, VolumeCurrent.flux A R x z 0 t q) = 3/4 * ‖x‖^2 + energy A z t := by
  unfold VolumeCurrent.flux
  rw [current_integral _ (band_preserved A 0 t hx) (band_preserved A 0 t hb),
    LinearIsometryEquiv.norm_map]
  rfl

theorem column (t : ℝ) (hlr : l ≤ r) (hx : Band R x) (hb : Band R z) :
    (∫ q in l..r, VolumeCurrent.flux A R x z 0 t q) ≤ 3/4 * ‖x‖^2 + energy A z t := by
  rw [intervalIntegral.integral_of_le hlr,← total A t hx hb]
  exact setIntegral_le_integral
    (current_integrable (A.C t) (band_preserved A 0 t hx) (band_preserved A 0 t hb))
    (Eventually.of_forall (fun q => flux_nonneg A R x z 0 t q))

#print axioms trace_square
#print axioms trace_pair
#print axioms current_integrable
#print axioms current_integral
#print axioms energy
#print axioms total
#print axioms column

end ADM.Gowdy.VolumeTravel
