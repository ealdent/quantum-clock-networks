import Formal.ClockBandReadPositive

/-!
The same finite source supports two different exact
preparation budgets. With only the origin unknown, two
are necessary and sufficient. With arbitrary shared
diagonal phases, r+1 are necessary and sufficient.
The difference is unbounded even at high report rate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandRead
open Readout Resonance Register Offset Apparatus Grouped

open BandFilter BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {w : Window d r} {a : Path r}


variable {T : Operator Z} {H F : Z → ℝ} {ρ : Mat Z}

theorem one_copy (h : ∀ t : ℝ, probability T
    (ExchangeRead.shifted F ρ (t + signed (!f) s)) = 0) (t : ℝ) :
    probability T (ExchangeRead.shifted F ρ (t + signed f s)) = 0 := by
  simpa only [sub_add_cancel] using h (t + signed f s - signed (!f) s)

structure TwoReader (H F : Z → ℝ) (ρ : Mat Z) (s c : ℝ)
    (U : Bool → Operator (Z × Z)) : Prop where
  device : Reservoir.POVM (Abstain.record U)
  laws : ∀ o, Epoch.Admissible H F (Abstain.record U o)
  positive : 0 < c
  right : ∀ t f, Abstain.answer U F ρ t s f f = c
  wrong : ∀ t f, Abstain.answer U F ρ t s f (!f) = 0

theorem time_only (p : 0 < r) (h : 4*r ≤ d) :
    TwoReader (BandClock.total d) (localClock d) (band d r) BandFilter.delay
      (rate d r) (reader d r) :=
  ⟨measurement p h,legal_reader _ _,positive p h,correct _ _,certain _ _⟩

theorem separation (p : 0 < r) (h : 4*r ≤ d) :
    State (band d r) ∧ Commute (totalLaw (FlatClock.first d) (FlatClock.second d))
      (band d r) ∧ (band d r).rank = r ∧
    (∀ n, Achievable (BandClock.total d) (localClock d) (band d r) n ↔ r+1 ≤ n) ∧
    TwoReader (BandClock.total d) (localClock d) (band d r) BandFilter.delay
      (rate d r) (reader d r) ∧ 1-error d r ≤ rate d r := by
  have b : r < d := by omega
  exact ⟨source p b.le,conserved d r,BandClock.rank p b,cost p b,
    time_only p h,guaranteed p h⟩

theorem diverge (p : 0 < r) :
    let d := lengthFor r
    (∀ n, Achievable (BandClock.total d) (localClock d) (band d r) n ↔ r+1 ≤ n) ∧
    TwoReader (BandClock.total d) (localClock d) (band d r) BandFilter.delay
      (rate d r) (reader d r) ∧ 1-1/(r:ℝ) < rate d r :=
  ⟨(separation p (large p)).2.2.2.1,time_only p (large p),growing p⟩

end ClockNetwork.BandRead
