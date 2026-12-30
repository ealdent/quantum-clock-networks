import TorusOsgoodBracketLimit

/-! # Uniform low-cylindrical commutator for the actual clipped Hamiltonian -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


theorem clock_sections (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ j : ℝ, 0 ≤ j ∧ ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (t k : ℝ), 0 ≤ k → ∀ {B : Detector} {G : Probe (Mode R)}
        (hg : BddTwo G) (hl : B.Lifts (embed R) G),
        (∀ z, secondCost Finset.univ hg.symbol z ≤ frame.hbar^2*k^2) →
        ClockSections frame ρ w t (j*k) B (clockBracket frame ρ w t hg hl) := by
  obtain ⟨j,hj,hK⟩ := generator_cost β ρ w R
  refine ⟨j,hj,?_⟩
  intro frame hb t k hk B G hg hl hG
  obtain ⟨S,hs,h⟩ := exhaustion R
  exact ⟨S,_,hs,bracket_limit frame ρ w t hg hl hs h,Eventually.of_forall fun n =>
    bracketPart_section t (h n) hg hl hj hk (hK frame hb _ _ t) hG⟩

theorem clock_commutator (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ j : ℝ, 0 ≤ j ∧ ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (t k : ℝ), 0 ≤ k → ∀ {B : Detector} {G : Probe (Mode R)}
        (hg : BddTwo G) (hl : B.Lifts (embed R) G),
        (∀ z, secondCost Finset.univ hg.symbol z ≤ frame.hbar^2*k^2) →
        ‖bracket frame.hbar (clockK frame ρ w t).act B.act -
          (clockBracket frame ρ w t hg hl).act‖ ≤ j*k*frame.hbar := by
  obtain ⟨j,hj,hK⟩ := clock_sections β ρ w R
  exact ⟨j,hj,fun frame hb t k hk _ _ hg hl hG =>
    (hK frame hb t k hk hg hl hG).sections.error frame.hbar_pos⟩

#print axioms clock_sections
#print axioms clock_commutator
end ADM.Quantum.Osgood
