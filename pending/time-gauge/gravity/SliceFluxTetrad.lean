import SliceFluxArray

/-! # Graph-independent global readout and same-graph locality of the physical detectors -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {c ħ : ℝ} {τ σ : R}

theorem array_transfer (h : Spacelike (conformal c τ)) (k : Spacelike (conformal c σ))
    (hh : 0 < ħ) (G : Data) :
    ∃ H : Data, observable k (array k ħ H) = observable h (array h ħ G) ∧
      pulse k (array k ħ H) = pulse h (array h ħ G) := by
  refine ⟨dial c hh σ (move h (conformal c σ) (array h ħ G)),?_⟩
  rw [array_dial k hh]
  exact ⟨same_operator h k _,same_pulse h k _⟩

theorem array_locality (h : Spacelike (conformal c τ)) (ħ : ℝ) (F G : Data)
    (hs : ∀ x, ¬ ZeroAt G x → ∀ᶠ y in 𝓝 x, ZeroAt F y) :
    Commute (observable h (array h ħ F)) (observable h (array h ħ G)) ∧
      ∀ r t, Commute (pulse h (array h ħ F) r) (pulse h (array h ħ G) t) := by
  apply same_graph
  intro x hx
  refine (hs x (fun hz => hx (array_zero h hz ħ))).mono ?_
  exact fun _ hy => array_zero h hy ħ

theorem single_zero {g : R} {x : Point} (u : Tidal.Slot) (hz : eval x g = 0) :
    ZeroAt (single g u) x := by
  cases u <;> constructor <;> intro j k <;> simp [single,unitEntry,apply_ite,hz]

theorem detector_locality (h : Spacelike (conformal c τ)) (ħ : ℝ) (u v : Tidal.Slot)
    (f g : R) (hs : ∀ x, eval x g ≠ 0 → ∀ᶠ y in 𝓝 x, eval y f = 0) :
    Commute (observable h (detector h ħ u f)) (observable h (detector h ħ v g)) ∧
      ∀ r t, Commute (pulse h (detector h ħ u f) r) (pulse h (detector h ħ v g) t) := by
  rw [← array_single,← array_single]
  apply array_locality
  intro x hx
  exact (hs x (fun hz => hx (single_zero v hz))).mono fun _ hy => single_zero u hy

#print axioms array_transfer
#print axioms array_locality
#print axioms single_zero
#print axioms detector_locality

end ADM.Slice.GraphFlux
