import TorusCanonicalTransfer
import TorusCanonicalConvention

/-! # From a calibrated instrument to a radiative observable -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open Fock.Convention (convert convert_norm convert_continuous convert_radiation convert_star)

/-- An isometric encoding and the corresponding physical operations. The
level may change with h but is common to every operation. -/
structure Measurement (s c a : ℝ) where
  prepare : ℝ → Fock.Space →ₗᵢ[ℂ] ↥neutral
  sample : ℝ → ScaleTT.Frame → Reading a → Device → End
  controlled : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β t B, ‖sample h β t B‖ ≤ ‖B‖ ∧
    star (sample h β t B) = sample h β t (star B)
  limit : ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] {B : T → Device}
      {K : Set Fock.Space} {ε C : ℝ}, (∀ i, ‖B i‖ ≤ C) →
      (∀ x, Continuous (fun i => B i x)) → IsCompact K → 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ i,
      ‖sample h β t (B i) (prepare h x) - prepare h (radiation s c t (B i) x)‖ < ε

def referenceReading (w : Window u a) : Reading a := ⟨0,by simpa using w.pos.le⟩

theorem referenceReading_separated (t : Reading a) (B : Device) :
    separated s c (referenceReading w) t B = radiation s c t B := by
  simp [separated,referenceReading,elapsed,radiation]

def code (n : ℕ) : Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (J.physical n).comp Fock.Convention.V.toLinearIsometry

variable {ρ w J} {D : Layout J} {N : ℝ → ℕ}

/-- Readout calibrated at referenceReading and at the chosen endpoint. -/
def Runs.measurement (hf : Runs ρ w D N) : Measurement s c a where
  prepare h := code J (N h)
  sample h β t B := readout ρ w D (N h) (atPlanck β h) (referenceReading w) t (convert B)
  controlled := Eventually.of_forall fun _ _ _ _ =>
    ⟨(readout_norm ..).trans_eq (convert_norm _),by rw [readout_star,convert_star]⟩
  limit := by
    intro T _ _ B K ε C hb hc hK he
    have hb' (i) : ‖convert (B i)‖ ≤ C := (convert_norm _).trans_le (hb i)
    filter_upwards [Runs.readout_limit hf hb' (convert_continuous hc)
      (hK.image Fock.Convention.V.continuous) he] with h hh β hm x hx t i
    have he' := hh β hm _ (mem_image_of_mem _ hx) (referenceReading w) t i
    rw [referenceReading_separated,convert_radiation] at he'
    exact he'

theorem Runs.measurement_sample (hf : Runs ρ w D N) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (B : Device) :
    hf.measurement.sample h β t B =
      readout ρ w D (N h) (atPlanck β h) (referenceReading w) t (convert B) := rfl

#print axioms referenceReading_separated
#print axioms Runs.measurement_sample

end ADM.Quantum.Osgood.Quadratic.Canonical
