import Formal.ClockPhaseAccuracyWindow

/-!
A nominal device with uniform success c and zero false
reports remains a two-port POVM. Express both guaranteed
probabilities in terms of the accumulated phase error.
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
open ExchangeRead (twins shifted)
open scoped Kronecker
variable {U : Bool → Operator (Z × Z)} {L : Z → ℝ} {D : Operator (Z × Z)}
variable {ε η τ : ℝ} {b : Bool}

def Safe (U : Bool → Operator (Z × Z)) (G : Z → ℝ) (σ : Mat Z) (τ s c δ : ℝ) :=
  ∀ t, |t| ≤ τ → ∀ f,
    Close δ c (Abstain.answer U G σ t s f f) ∧
    Close δ 0 (Abstain.answer U G σ t s (!f) f)

theorem readout {c : ℝ} (h : State ρ) (v : BandRead.TwoReader H F ρ s c U)
    (u : ∀ i, |G i-F i| ≤ ε) (b : ∀ i, |L i| ≤ η)
    (k : exposure η ε τ s ∈ Set.Icc 0 (π/2)) :
    Safe U G (rotate (twist L) ρ) τ s c (exposure η ε τ s) := by
  intro t a f
  have p := (Abstain.proper.mpr v.device).1
  have g := window h (p f) u b a k f
  have z := window h (p (!f)) u b a k f
  change Close _ (Abstain.answer U F ρ t s f f) _ at g
  change Close _ (Abstain.answer U F ρ t s (!f) f) _ at z
  have w := v.wrong t (!f)
  rw [Bool.not_not] at w
  rw [w] at z
  rw [v.right] at g
  exact ⟨g,z⟩

theorem intervals {c : ℝ} (u : Safe U G σ τ s c δ) (p : |t| ≤ τ) (f : Bool) :
    Abstain.answer U G σ t s f f ∈ Set.Icc (floorRate δ c) (1-floorRate δ (1-c)) ∧
    Abstain.answer U G σ t s (!f) f ≤ sin δ ^ 2 :=
  ⟨both (u t p f).1,leakage (u t p f).2 rfl⟩

theorem risk {c : ℝ} (u : Safe U G σ τ s c δ) (p : |t| ≤ τ) (f : Bool) :
    c - δ ≤ Abstain.answer U G σ t s f f ∧
    Abstain.answer U G σ t s (!f) f ≤ δ ^ 2 := by
  have y := (u t p f).1
  have b := sin_le y.radius.1
  exact ⟨by linarith only [(le_abs_self _).trans (deviation y),b],
    (intervals u p f).2.trans (pow_le_pow_left₀ (sine y) b _)⟩

end ClockNetwork.PhaseAccuracy
