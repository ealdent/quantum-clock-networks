import GowdyVolumeUnitaryPair

/-! # Bandwidth and division independence on the dense core -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

theorem consistent {S : ℝ} {w : Kin E} (c : ℝ)
    (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hS : 0 ≤ S) (hw : TimesK w x) (hx' : Band S x) (hb' : Band S w) :
    regular G c hR hz hx hb = regular G c hS hw hx' hb' := by
  have he := times_inj hz hw
  subst w
  apply Lp.ext
  filter_upwards [regular_ae G c hR hz hx hb,regular_ae G c hS hw hx' hb'] with b h h'
  rw [h,h',pair,pair,f_band A hx hx',g_band G hb hb']

theorem chart_spec (c : ℝ) (v : core (E := E)) :
    ∃ y : Kin (Fibre E F), ∀ {R : ℝ} {z : Kin E} (hR : 0 ≤ R) (hz : TimesK z v.val)
      (hx : Band R v.val) (hb : Band R z), y = regular G c hR hz hx hb := by
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  exact ⟨regular G c hR hz hx hb,fun hS hw h₁ h₂ => consistent G c hR hz hx hb hS hw h₁ h₂⟩

def onCore (c : ℝ) (v : core (E := E)) : Kin (Fibre E F) := (chart_spec G c v).choose

theorem onCore_eq (c : ℝ) (v : core (E := E)) (hR : 0 ≤ R) (hz : TimesK z v.val)
    (hx : Band R v.val) (hb : Band R z) : onCore G c v = regular G c hR hz hx hb :=
  (chart_spec G c v).choose_spec hR hz hx hb

theorem onCore_ae (c : ℝ) (v : core (E := E)) (hR : 0 ≤ R) (hz : TimesK z v.val)
    (hx : Band R v.val) (hb : Band R z) :
    ⇑(onCore G c v) =ᵐ[volume] pair G R v.val z c := by
  rw [onCore_eq G c v hR hz hx hb]
  exact regular_ae G c hR hz hx hb

theorem onCore_norm (c : ℝ) (v : core (E := E)) : ‖onCore G c v‖ = ‖v‖ := by
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  rw [onCore_eq G c v hR hz hx hb,regular_norm]
  rfl

theorem onCore_event (c : ℝ) (v : core (E := E)) {S : Set ℝ} (hS : MeasurableSet S) :
    ‖ArealWindow.event hS (onCore G c v)‖^2 = ‖(crossing A c).event hS v.val‖^2 := by
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  rw [onCore_eq G c v hR hz hx hb,regular_event,VolumeSpectral.Family.event_norm_sq]

#print axioms consistent
#print axioms chart_spec
#print axioms onCore
#print axioms onCore_eq
#print axioms onCore_ae
#print axioms onCore_norm
#print axioms onCore_event

end ADM.Gowdy.VolumeUnitary
