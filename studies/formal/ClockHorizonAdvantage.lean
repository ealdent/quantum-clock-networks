import Formal.ClockHorizonBend

/-!
Compare the short-window accuracy of one report with the long-window bound on that same event. The two guarantees are simultaneous.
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


def report (d r : ℕ) := BandFilter.reader d r true
def detect (d r D : ℕ) (t : ℝ) (f : Bool) :=
  flag (report d r) (Freq d D) (band d r) t BandFilter.delay f
def margin (d r D : ℕ) (τ : ℝ) :=
  BandRead.rate d r - angle d D τ - angle d D τ^2

theorem proper (p : 0 < r) (q : 4*r ≤ d) : Effect (report d r) :=
  (BandFilter.measurement p q).1 (some true)

theorem start (p : 0 < r) (q : 4*r ≤ d) (h : 0 < D)
    (g : angle d D τ ∈ Set.Icc 0 (π/2)) (w : |t| ≤ τ) :
    margin d r D τ ≤ detect d r D t true - detect d r D t false := by
  have a : BandRead.rate d r - angle d D τ ≤ detect d r D t true :=
    (early p q h g w true).2.1
  have b : detect d r D t false ≤ angle d D τ^2 := (early p q h g w false).2.2.2
  exact sub_le_sub a b

theorem later (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d < D) (c : ℝ) :
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      detect d r D t true - detect d r D t false ≤ bound d r :=
  QuadraticLadder.period u p (by omega) BandFilter.delay c (proper p q)

theorem change (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d < D)
    (g : angle d D τ ∈ Set.Icc 0 (π/2)) (w : |t| ≤ τ) (c : ℝ) :
    ∃ v ∈ Set.Ico c (c+EpochPeriod.length D), ∃ f,
      (margin d r D τ - bound d r)/2 ≤ |detect d r D t f-detect d r D v f| := by
  have a := start p q (by omega) g w
  obtain ⟨v,s,h⟩ := later p q u c
  refine ⟨v,s,?_⟩
  by_contra! b
  linarith only [a,h,(abs_lt.mp (b true)).2,(abs_lt.mp (b false)).1]

end ClockNetwork.Horizon
