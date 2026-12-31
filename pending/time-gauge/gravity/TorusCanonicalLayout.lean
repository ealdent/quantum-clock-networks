import TorusCanonicalTracks
import TorusCanonicalRadiation

/-! # Finite preparation and readout for a whole radiative Hilbert space. -/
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

abbrev Device := Fock.Space →L[ℂ] Fock.Space

/-- Select arbitrary finite occupation lists covering every fixed label
eventually. The active set must also contain all the neutralizing sites. -/
structure Layout where
  labels : ℕ → Finset (Multiset WaveMode)
  sites : ℕ → Finset Site
  exhaust : Tendsto labels atTop atTop
  reaches : Tendsto sites atTop atTop
  captures : ∀ n, carrierSites J n (labels n) ⊆ sites n

theorem layout_exists : Nonempty (Layout J) := by
  obtain ⟨F,hF⟩ := exists_seq_tendsto (atTop : Filter (Finset (Multiset WaveMode)))
  obtain ⟨A,hA⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  exact ⟨F,fun n => A n ∪ carrierSites J n (F n),hF,
    tendsto_atTop_mono (f := A) (fun _ => Finset.subset_union_left) hA,
    fun _ => Finset.subset_union_right⟩

variable {J} (D : Layout J)

abbrev Runs (N : ℝ → ℕ) :=
  Tracks ρ w D.sites (fun n => J.physical n) N

theorem runs_exist (cost : ℕ → ℝ) :
    ∃ N, Runs ρ w D N ∧ Tendsto (fun h => h * cost (N h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  letI := physical_countable
  letI : SecondCountableTopology Fock.Space :=
    Topology.IsEmbedding.secondCountableTopology (J.physical 0).isometry.isEmbedding
  exact tracks_exists ρ w D.sites (fun n => J.physical n) (fun n => (J.physical n).isometry) cost

def readout (n : ℕ) (β : ScaleTT.Frame) (r t : Reading a) (B : Device) : End :=
  observe (experiment ρ w (D.sites n) β r t) (carrierOp J n (D.labels n) B).val

theorem readout_norm (n : ℕ) (β : ScaleTT.Frame) (r t : Reading a) (B : Device) :
    ‖readout ρ w D n β r t B‖ ≤ ‖B‖ :=
  (observe_norm ..).trans_le (carrierOp_norm ..)

theorem readout_star (n : ℕ) (β : ScaleTT.Frame) (r t : Reading a) (B : Device) :
    star (readout ρ w D n β r t B) = readout ρ w D n β r t (star B) := by
  rw [readout,←observe_star,readout,←carrierOp_star]
  rfl

#print axioms layout_exists
#print axioms runs_exist
#print axioms readout_norm
#print axioms readout_star

end ADM.Quantum.Osgood.Quadratic.Canonical
