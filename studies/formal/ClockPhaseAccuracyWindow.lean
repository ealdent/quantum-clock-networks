import Formal.ClockPhaseAccuracyPorts

/-!
If each level is wrong by at most ε and the common
initial phases by at most η radians, relative to a
bounded origin interval, charge both ports and the delay.
The bound is uniform over all effects and input states.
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

def exposure (η ε τ s : ℝ) := 2*η + ε * (2*τ+|s|)

omit [Fintype Z] in
theorem single (u : ∀ i, |G i-F i| ≤ ε) (b : ∀ i, |L i| ≤ η)
    (t : ℝ) (i : Z) : |drift F G L t i| ≤ η+ε*|t| := by
  rw [drift]
  refine (abs_add_le ..).trans (add_le_add (b i) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (u i) (abs_nonneg _)

omit [Fintype Z] in
theorem accumulated (u : ∀ i, |G i-F i| ≤ ε) (b : ∀ i, |L i| ≤ η)
    (p : |t| ≤ τ) (s : ℝ) (f : Bool) (x : Z × Z) :
    |joint F G L t s f x| ≤ exposure η ε τ s := by
  have g : 0 ≤ ε := (abs_nonneg _).trans (u x.1)
  have a : |t+signed f s| ≤ τ+|s| := by
    apply (abs_add_le ..).trans
    exact add_le_add p (by cases f <;> simp [signed])
  rw [joint,exposure]
  refine (abs_add_le ..).trans ((add_le_add (single u b _ _) (single u b _ _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left a g,mul_le_mul_of_nonneg_left p g]

theorem window (h : State ρ) (g : Effect D)
    (u : ∀ i, |G i-F i| ≤ ε) (b : ∀ i, |L i| ≤ η)
    (p : |t| ≤ τ) (k : exposure η ε τ s ∈ Set.Icc 0 (π/2)) (f : Bool) :
    Close (exposure η ε τ s)
      (probability D (twins F ρ t s f))
      (probability D (twins G (rotate (twist L) ρ) t s f)) := by
  rw [two F]
  exact controls g (ExchangeRead.prepared h _ _ _ _) k (accumulated u b p s f)

omit [Fintype Z] in
theorem none (ρ : Mat Z) : rotate (twist 0) ρ = ρ := by
  ext i j : 1
  simp [rotate,twist,spin,rotation]

theorem detune (h : State ρ) (g : Effect D)
    (u : ∀ i, |G i-F i| ≤ ε) (p : |t| ≤ τ)
    (k : ε * (2*τ+|s|) ∈ Set.Icc 0 (π/2)) (f : Bool) :
    Close (ε * (2*τ+|s|))
      (probability D (twins F ρ t s f)) (probability D (twins G ρ t s f)) := by
  simpa only [exposure,mul_zero,zero_add,none] using
    window h g u (show ∀ i, |(0:Z → ℝ) i| ≤ 0 by simp) p
      (s:=s) (by simpa [exposure] using k) f

end ClockNetwork.PhaseAccuracy
