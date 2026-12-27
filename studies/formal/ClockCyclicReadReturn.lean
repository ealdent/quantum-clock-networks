import Formal.ClockCyclicReadMass

/-!
A return after m doubled delays is enough for the finite bound. The purity-to-diagonal ratio can exceed m. Orthogonal cyclic readings still characterize equality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


theorem bound (h : State ρ) (p : 0 < m) (g : shifted F ρ (2*m*s) = ρ) :
    ExchangeRead.contrast F ρ s ≤ purity ρ * PhaseCircle.constant m := by
  have c := PhaseCircle.maximum p (admissible h p g)
  rwa [ExchangeLimit.score,ExchangeLimit.total h] at c

theorem sharp (h : State ρ) (p : 0 < m) (g : shifted F ρ (2*m*s) = ρ) :
    ExchangeRead.contrast F ρ s = purity ρ * PhaseCircle.constant m ↔
      ExchangeLimit.Ticks m F ρ s := by
  have u := admissible h p g
  rw [ExchangeLimit.tick_test h p]
  constructor
  · intro a
    obtain ⟨e,r⟩ := (PhaseCircle.equality p u).mp
      (by rwa [ExchangeLimit.score,ExchangeLimit.total h])
    have b := PhaseCircle.recover p u (PhaseCircle.grid_mean e r)
    intro k v w
    exact (ExchangeLimit.overlap h F s k).symm.trans (b.cancels k v w)
  intro c
  have j : PhaseCircle.Rule m (ExchangeLimit.mass ρ) (ExchangeLimit.gap F s) :=
    ⟨u.weights,fun k i b => (ExchangeLimit.overlap h F s k).trans (c k i b)⟩
  have a : 0 ≤ purity ρ := (ExchangeLimit.scale h).1.le.trans (ExchangeLimit.scale h).2.1
  have b := PhaseCircle.bound p (PhaseCircle.admissible p a) j
    ((PhaseCircle.total p _).trans (ExchangeLimit.total h).symm)
  rw [PhaseCircle.polygon p,ExchangeLimit.score] at b
  exact le_antisymm (bound h p g) b

end ClockNetwork.CyclicRead
