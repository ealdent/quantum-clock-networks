import Formal.ClockBandDetunePair

/-!
Compare the same state under two Hamiltonian pairs in
one optimization problem. Keep the dimensions, endpoint
energies and populated total energies fixed. The jump in
exact preparation cost is unbounded.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


def ExactCost (F : Z → ℝ) (ρ : Mat Z) (m : ℕ) :=
  (∀ n, Possible (Unknown F) F ρ n ↔ m ≤ n) ∧
    ∀ s t, s < t → ∀ n, Possible (Origins F s t) F ρ n ↔ m ≤ n

theorem regular (p : 0 < r) (h : 4*r ≤ d) :
    ExactCost (localClock d) (band d r) 2 := by
  have b := BandRead.time_only p h
  exact ⟨fun _ => pair_cost b,fun _ _ v _ =>
    (any_interval (source p (by omega)) v).trans (pair_cost b)⟩

theorem changed (y : Ladder A B δ) (c : Resolves (ExchangeRead.localFreq A) (band d r))
    (p : 0 < r) (h : r < d) :
    ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) :=
  ⟨all_times y c p h,fun _ _ b => interval y c p h b⟩

theorem comparison (u : 2 ≤ d) (w : 0 < δ) :
    ∃ A B : Fin d → ℝ, Ladder A B δ ∧ ∀ r, 0 < r → 4*r ≤ d →
      State (band d r) ∧ (band d r).rank = r ∧
      Commute (totalLaw (FlatClock.first d) (FlatClock.second d)) (band d r) ∧
      Commute (totalLaw A B) (band d r) ∧
      ExactCost (localClock d) (band d r) 2 ∧
      ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ∧
      ∀ n, Achievable (EnergyShell.energy A B) (ExchangeRead.localFreq A)
        (band d r) n ↔ r+1 ≤ n := by
  obtain ⟨A,B,y,g⟩ := ladders u w
  refine ⟨A,B,y,fun r p h => ?_⟩
  have q : r < d := by omega
  exact ⟨source p q.le,BandClock.rank p q,conserved d r,physical y r,regular p h,
    changed y (g r) p q,achieve y p q⟩

theorem jump (p : 0 < r) (w : 0 < δ) :
    let d := BandRead.lengthFor r
    ∃ A B : Fin d → ℝ, Ladder A B δ ∧
      ExactCost (localClock d) (band d r) 2 ∧
      ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ∧
      BandRead.TwoReader (BandClock.total d) (localClock d) (band d r)
        BandFilter.delay (BandRead.rate d r) (BandFilter.reader d r) ∧
      1-1/(r:ℝ) < BandRead.rate d r := by
  have h := BandRead.large p
  obtain ⟨A,B,y,g⟩ := ladders (d:=BandRead.lengthFor r) (by omega) w
  exact ⟨A,B,y,regular p h,changed y (g r) p (by omega),BandRead.time_only p h,
    BandRead.growing p⟩

end ClockNetwork.BandDetune
