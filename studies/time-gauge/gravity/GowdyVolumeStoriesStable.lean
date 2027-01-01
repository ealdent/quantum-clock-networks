import GowdyVolumeStoriesWindow

/-! # From subsequential trajectories to a full uniform entanglement limit -/
noncomputable section
namespace ADM.Gowdy.VolumeStories
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumeChannel VolumeEntangled
open ArealFourier (tensor tensor_norm fourier)
open VolumeRotor (separation le_separation separation_le lattice)
open VolumeSequence (Matches)
open VolumeStrong (Budget Concentrates)
open VolumeFloor (primitive)
open VolumePhase (μ)
open VolumeGraph (Refines)
open scoped InnerProductSpace ENNReal
open VolumeConcentration (Calibration calibrate travel)
variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}

/-- The same two preparations work along the full sequence, for any complex
superposition and all admissible time-dependent subtractions. -/
def Stable (N m : ℕ → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
    (δ η : ℕ → ℝ) (hbar H D R : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ α β : ℂ, α ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ t : ℝ, a ≤ |t| → |t| ≤ H →
      TestAll (VolumeMoving.physical (lattice (N i) (m i) (δ i) (η i) hbar))
        (VolumeTrial.state (N i) (m i) (δ i) (η i) hbar)
        (VolumeNarrow.state (N i) (m i) (δ i) (η i) hbar R) (N i) t α β (packet (D*a) 0) ε

theorem stable (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ i, 0 < δ i) (hη : ∀ i, 0 < η i)
    (hb : Budget N (fun n => VolumeStrong.envelope (m n) (δ n) (η n) hbar)) (hH : 0 < H) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ Stable N m δ η hbar H D R ∧
      ∃ (φ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono φ ∧
        VolumePairRef.Limit N m δ η hbar H D R φ g l u := by
  obtain ⟨R,hR,hall⟩ := VolumePairRef.extract_all hr (Eventually.of_forall hδ)
    (Eventually.of_forall hη) hH hD
  refine ⟨R,hR,?_,hall id strictMono_id⟩
  intro a ha α β hα ε hε
  by_contra h
  obtain ⟨ξ,hξ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push Not at hbad
  choose t ht ht' he using hbad
  obtain ⟨τ,g,l,u,hτ,hp⟩ := hall ξ hξ
  have hh := on_window hp hr.sites (hξ.comp hτ) hb ha hD
    (t := t ∘ τ) (fun i => ⟨ht _,ht' _⟩) (β := β) hα hε
  obtain ⟨i,hi⟩ := hh.exists
  exact he (τ i) hi

#print axioms stable

end ADM.Gowdy.VolumeStories
