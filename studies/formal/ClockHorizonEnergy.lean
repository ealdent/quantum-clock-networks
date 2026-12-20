import Formal.ClockHorizonAdvantage

/-!
Exactly conserving both input energies is compatible with a strong dependence on the common relative origin. A strict gap excludes invariance under that additional translation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


def Conserves (M : Operator (Site d × Site d)) (dH : Site d → ℝ) :=
  Commute (Epoch.law (fun x => dH x.1)) (mat M) ∧
  Commute (Epoch.law (fun x => dH x.2)) (mat M)

theorem physical (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d < D) :
    State (band d r) ∧ ExchangeRead.Stationary (H d D) (band d r) ∧
    Reservoir.POVM (Abstain.record (BandFilter.reader d r)) ∧
    ∀ o, Conserves (Abstain.record (BandFilter.reader d r) o) (H d D) := by
  have w : 0 < d := by omega
  have a := (QuadraticLadder.package w u (lt_add_one _)).1
  exact ⟨BandClock.source p (by omega),QuadraticLadder.stationary _ _ _,
    BandFilter.measurement p q,BandDetune.allowed a r⟩

theorem separation (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d < D)
    (b : 0 ≤ τ) (g : angle d D τ ∈ Set.Icc 0 (π/2))
    (k : bound d r < margin d r D τ) :
    Conserves (report d r) (H d D) ∧
    ¬Commute (Epoch.law (Epoch.gather (Freq d D))) (mat (report d r)) := by
  refine ⟨(physical p q u).2.2.2 (some true),fun e => ?_⟩
  have v := start p q (by omega) g (show |(0:ℝ)| ≤ τ by rwa [abs_zero])
  exact k.not_ge (v.trans (QuadraticLadder.constrained u p (by omega) _ _ (proper p q) e))

end ClockNetwork.Horizon
