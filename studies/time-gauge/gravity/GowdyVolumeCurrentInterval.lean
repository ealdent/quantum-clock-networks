import GowdyVolumeCurrentContinuous

/-! # Exact flux through any finite interval -/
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

variable (A : Model E)

theorem flux_interval (a l r c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (∫ t in l..r, flux A R x z a t c) =
      ‖left c (fourier ((history A).U a l x))‖^2 -
        ‖left c (fourier ((history A).U a r x))‖^2 := by
  obtain ⟨w, hw, _⟩ := multiply hR hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (f := fun t => ‖left c (fourier ((history A).U a t x))‖^2)
    (f' := fun t => -flux A R x z a t c)
    (fun t _ => cumulative_rate A a t hz hw hx hb c)
    ((flux_continuous A R x z a c).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  exact neg_eq_iff_eq_neg.mp h |>.trans (neg_sub _ _)

theorem flux_right (a l r c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (∫ t in l..r, flux A R x z a t c) =
      ‖right c (fourier ((history A).U a r x))‖^2 -
        ‖right c (fourier ((history A).U a l x))‖^2 := by
  rw [flux_interval A a l r c hR hz hx hb]
  have h (t : ℝ) := VolumeFlow.partition c (fourier ((history A).U a t x))
  simp only [LinearIsometryEquiv.norm_map] at h
  linarith only [h l,h r]

theorem flux_le (a l r c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x)
    (hx : Band R x) (hb : Band R z) :
    (∫ t in l..r, flux A R x z a t c) ≤ ‖x‖^2 := by
  rw [flux_interval A a l r c hR hz hx hb]
  have h := VolumeFlow.partition c (fourier ((history A).U a l x))
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at h
  exact (sub_le_self _ (sq_nonneg _)).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans h.le)

#print axioms flux_interval
#print axioms flux_right
#print axioms flux_le

end ADM.Gowdy.VolumeCurrent
