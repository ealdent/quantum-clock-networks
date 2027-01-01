import GowdyVolumeAccelPacket
import GowdyVolumeTravelFlux
import Mathlib.MeasureTheory.Integral.Prod

/-! # Velocity as the rate of integrated right-tail displacement

No assumption about the initial first moment of the readout is used.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)
open VolumeTrace VolumeCurrent

variable {R : ℝ} {x z : Kin E} {A : Model E}

theorem velocity_flux (A : Model E) (a b : ℝ) (hx : Band R x) (hb : Band R z) :
    (∫ c : ℝ, VolumeCurrent.flux A R x z a b c) = packetVelocity A a x z b := by
  unfold VolumeCurrent.flux
  rw [VolumeTravel.current_integral _ (band_preserved A a b hx) (band_preserved A a b hb),
    LinearIsometryEquiv.norm_map]
  rfl

theorem velocity_continuous (S : Expansion A) (a : ℝ) (x z : Kin E) :
    Continuous (packetVelocity A a x z) :=
  continuous_iff_continuousAt.mpr fun b => (packet_derivative S a b x z).continuousAt

private theorem rect {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F))
    (hn : ∀ t q, 0 ≤ F t q) (hi : ∀ t, Integrable (F t))
    {v : ℝ → ℝ} (hv : Continuous v) (he : ∀ t, (∫ q, F t q) = v t) (l r : ℝ) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc l r)).prod volume) := by
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,?_⟩
  have ha : Integrable v (volume.restrict (Set.uIoc l r)) :=
    intervalIntegrable_iff.mp (hv.intervalIntegrable l r)
  refine ha.congr (Eventually.of_forall fun t => ?_)
  change v t = ∫ q, ‖F t q‖
  rw [← he t]
  exact integral_congr_ae (Eventually.of_forall fun q => (Real.norm_of_nonneg (hn t q)).symm)

theorem integrable_flux_rectangle (S : Expansion A) (a l r : ℝ) (hx : Band R x) (hb : Band R z) :
    Integrable (Function.uncurry (VolumeCurrent.flux A R x z a))
      ((volume.restrict (Set.uIoc l r)).prod volume) := by
  refine rect (F := VolumeCurrent.flux A R x z a) (flux_joint A R x z a) (flux_nonneg A R x z a) ?_
    (velocity_continuous S a x z) (fun t => velocity_flux A a t hx hb) l r
  intro t
  change Integrable (fun c => current (A.C t) R c ((history A).U a t x) ((history A).U a t z))
  exact VolumeTravel.current_integrable (A.C t)
    (band_preserved A a t hx) (band_preserved A a t hb)

def tails (A : Model E) (a : ℝ) (x : Kin E) (l r c : ℝ) : ℝ :=
  ‖right c (fourier ((history A).U a r x))‖^2 -
    ‖right c (fourier ((history A).U a l x))‖^2

theorem tails_integrable (S : Expansion A) (a l r : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    Integrable (tails A a x l r) := by
  have h := (integrable_flux_rectangle S a l r hx hb).integral_prod_right
  refine (h.smul (if l ≤ r then 1 else -1 : ℝ)).congr (Eventually.of_forall fun c => ?_)
  rw [tails,← flux_right A a l r c hR hz hx hb,
    intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rfl

theorem displacement (S : Expansion A) (a l r : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    (∫ c : ℝ, tails A a x l r c) = ∫ t in l..r, packetVelocity A a x z t := by
  simp_rw [tails,← flux_right A a l r _ hR hz hx hb,← velocity_flux A a _ hx hb]
  exact (intervalIntegral_integral_swap (integrable_flux_rectangle S a l r hx hb)).symm

def clockChange (A : Model E) (a : ℝ) (x : Kin E) (r : ℝ) := ∫ c : ℝ, tails A a x a r c

theorem change_derivative (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    HasDerivAt (clockChange A a x) (packetVelocity A a x z b) b := by
  have h := velocity_continuous S a x z
  have he : clockChange A a x = fun r => ∫ t in a..r, packetVelocity A a x z t :=
    funext fun r => displacement S a a r hR hz hx hb
  rw [he]
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem change_second (S : Expansion A) (a b : ℝ) (hR : 0 ≤ R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    HasDerivAt (deriv (clockChange A a x)) (packetAcceleration A a z b) b := by
  have he : deriv (clockChange A a x) = packetVelocity A a x z :=
    funext fun r => (change_derivative S a r hR hz hx hb).deriv
  rw [he]
  exact packet_derivative S a b x z


#print axioms velocity_flux
#print axioms velocity_continuous
#print axioms integrable_flux_rectangle
#print axioms tails
#print axioms tails_integrable
#print axioms displacement
#print axioms clockChange
#print axioms change_derivative
#print axioms change_second
end ADM.Gowdy.VolumeAccel
