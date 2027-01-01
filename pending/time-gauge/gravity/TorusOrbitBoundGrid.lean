import TorusOrbitBoundMinimum

/-! # Uniform approximation of an infimum by transported point tests -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {ι : Type} {E : ι → ℝ → Labels → ℝ}

/-- A finite set of angles works at a requested accuracy, for all times
and all raw inputs, regardless of stabilizers. -/
def Grid (T : ℝ) (E : ι → ℝ → Labels → ℝ) (F : ℝ → Detector) :=
  (∀ t, |t| ≤ T → ∀ z i, (F t).value z ≤ E i t z) ∧
  ∀ δ > 0, ∃ S : Finset ι, S.Nonempty ∧ ∀ t, |t| ≤ T → ∀ z,
    ∃ i ∈ S, E i t z ≤ (F t).value z + δ

/-- The point comparisons need no charge invariance or limiting source. -/
def Approximates (D C ε : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (E : ℝ → Labels → ℝ) (P : Trial T R) :=
  (∀ t, |t| ≤ T → ∀ z, |E t z - P.sample t z| ≤ ε) ∧ P.Safe D C ε β ρ w

theorem Approximates.of_point {E : ℝ → Labels → ℝ} {P : Trial T R}
    (hd : 0 < D) (hc : 0 ≤ C)
    (he : ∀ t, |t| ≤ T → ∀ z, |E t z - P.sample t z| ≤ ε)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ E t z)
    (hb : ∀ t (ht : |t| ≤ T) z,
      |P.total β ρ w ht z| ≤ C*phi D (E t z) + ε) :
    Approximates D C ε β ρ w E P := by
  refine ⟨he,fun t ht z => TangentBound.of_phi hd hc (hn t ht z) ?_ (hb t ht z)⟩
  linarith only [(abs_le.mp (he t ht z)).2]

theorem Barrier.of_grid (hd : 0 < D) (hc : 0 ≤ C)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ (F t).value z)
    (hg : Grid T E F)
    (hp : ∀ δ > 0, ∃ (R : Finset Site) (P : ι → Trial T R),
      ∀ i, Approximates D C δ β ρ w (E i) (P i)) :
    Barrier T D C β ρ w F := by
  refine ⟨hd,hc,hn,fun ε he => ?_⟩
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,P,hP⟩ := hp δ hδ
  obtain ⟨S,hs,hS⟩ := hg.2 δ hδ
  obtain ⟨B,hB,h⟩ := finite_minimum P hs hc (fun i => (hP i).2) hδ
  have hh (t : ℝ) (ht : |t| ≤ T) (z : Labels) :
      B.sample t z ≤ (F t).value z + 3*δ := by
    obtain ⟨i,hi,he'⟩ := hS t ht z
    linarith only [he',(h t z).1 i hi,(abs_le.mp ((hP i).1 t ht z)).1]
  refine ⟨R,B,fun t ht z => ?_,fun t ht z => (hB t ht z).weaken hc ?_ ?_⟩
  · obtain ⟨i,_,hi⟩ := (h t z).2
    have h' := hh t ht z
    unfold δ at h'
    have hl := (abs_le.mp ((hP i).1 t ht z)).2
    unfold δ at hl
    rw [abs_le]
    constructor <;> linarith only [he,hi,h',hl,hg.1 t ht z i]
  · have h' := hh t ht z
    unfold δ at h' ⊢
    linarith
  · unfold δ
    linarith

#print axioms Barrier.of_grid
end ADM.Quantum.Osgood
