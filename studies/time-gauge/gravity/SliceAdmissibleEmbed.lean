import SliceAdmissibleEmbedStays
import SliceAdmissibleTorusEinstein

/-! # Embedded horizontal lifts and their deformations for the Einstein band -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open EinsteinBand

variable {s c a t : ℝ} {u : Atlas s c}

theorem horizontal_lower (t : ℝ) : Lower (horizontal t) := by
  refine ⟨1,zero_lt_one,fun x y => ?_⟩
  rw [one_mul,Prod.norm_def]
  exact le_max_right _ _

theorem EU.horizontal_mem (h : ∀ x, jet (horizontal t) x ∈ Multi.common F) :
    horizontal t ∈ EU F spatial := ⟨Torus.horizontal_mem h, horizontal_lower t⟩

theorem EU.band_horizontal (w : Window u a) (b : Gauge u) (ht : |t| < a) :
    horizontal t ∈ EU (frames w b) spatial := ⟨Torus.band_horizontal w b ht,horizontal_lower t⟩

theorem EU.band_stays (w : Window u a) (b : Gauge u) (ht : |t| < a) {P : X → ℝ}
    (hp : ContDiff ℝ ∞ P) (hP : periodic P) :
    Stays (EU (frames w b) spatial) (frames w b) (horizontal t) P :=
  EU.stays (family w b) (band_periodic w b) (EU.band_horizontal w b ht) hp hP

theorem EU.band_approach (w : Window u a) (b : Gauge u) (ht : |t| < a) (x : X) :
    ∀ᶠ L in 𝓝 ((fderiv ℝ (horizontal t) x,fderiv ℝ (horizontal t) x) : J × J),
      ∃ T : ℕ → Surface,
      (∀ k, T k ∈ EU (frames w b) spatial ∧ SlopeSeparated x (Ripple.next x k) ∧
        jet (T k) x = (horizontal t x,L.1)) ∧
      Tendsto (fun k => jet (T k) (Ripple.next x k)) atTop (𝓝 (horizontal t x,L.2)) :=
  EU.approach (family w b) (band_periodic w b) (EU.band_horizontal w b ht) x

#print axioms EU.horizontal_mem
#print axioms EU.band_horizontal
#print axioms EU.band_stays
#print axioms EU.band_approach
end ADM.Slice.LocalAction.Torus
