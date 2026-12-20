import Formal.ClockPhaseAccuracyQubit

/-!
A rotation of a qubit through opposite coordinate
phases attains the sine-squared leakage bound. The
same test also attains the linear sine bound when the
initial probability is chosen appropriately.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


theorem chance (a : ℝ) : probability ToneRead.yes (point a) = cos a ^ 2 := by
  rw [point,prob_ray,ToneRead.born,DualTone.chance,add_div,cos_sq]

theorem shift (a : ℝ) (p : 0 ≤ δ) :
    State (point a) ∧ (∀ i, |move a (a-δ) i| ≤ δ) ∧
      probability ToneRead.yes (rotate (twist (move a (a-δ))) (point a)) =
        cos (a-δ) ^ 2 := by
  refine ⟨Abstain.state (ToneRead.normalized _),?_,by rw [turn,chance]⟩
  intro i
  cases i <;> simp [move,abs_of_nonneg p]

theorem sharp_zero (k : δ ∈ Set.Icc 0 (π/2)) :
    ∃ (ρ : Mat Bool) (F : Bool → ℝ), State ρ ∧ (∀ i, |F i| ≤ δ) ∧
      probability ToneRead.yes ρ = 0 ∧
      probability ToneRead.yes (rotate (twist F) ρ) = sin δ ^ 2 := by
  obtain ⟨g,p,b⟩ := shift (π/2) k.1
  exact ⟨_,_,g,p,by rw [chance,cos_pi_div_two];norm_num,by rw [b,cos_pi_div_two_sub]⟩

theorem sharp_change (k : δ ∈ Set.Icc 0 (π/2)) :
    ∃ (ρ : Mat Bool) (F : Bool → ℝ), State ρ ∧ (∀ i, |F i| ≤ δ) ∧
      probability ToneRead.yes (rotate (twist F) ρ) - probability ToneRead.yes ρ = sin δ := by
  obtain ⟨g,p,b⟩ := shift (π/4+δ/2) k.1
  refine ⟨_,_,g,p,?_⟩
  rw [b,chance,cos_sq,cos_sq,show 2*(π/4+δ/2-δ) = π/2-δ by ring,
    show 2*(π/4+δ/2) = π/2+δ by ring,cos_pi_div_two_sub,cos_add,cos_pi_div_two,sin_pi_div_two]
  ring

end ClockNetwork.PhaseAccuracy
