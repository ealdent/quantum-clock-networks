import Formal.ClockQuadraticLadderSidon

/-!
The two-copy optimum for the physical total energy collapses to the exchange formula for every delay, throughout each period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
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


def H (d D : ℕ) := EnergyShell.energy (left d D) (right d D)
def Freq (d D : ℕ) := ExchangeRead.localFreq (Y:=Fin d) (left d D)

theorem stationary (d D r : ℕ) :
    ExchangeRead.Stationary (H d D) (band d r) := by
  intro x y e
  obtain ⟨u,v⟩ := BandClock.present e
  rw [H,EnergyShell.energy,EnergyShell.energy,u,v,right,right]
  ring

theorem value (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s : ℝ) :
    Epoch.result (Freq d D) (BandClock.source p q) s =
      (1+ExchangeRead.contrast (Freq d D) (band d r) s)/2 :=
  Epoch.collapse _ (stationary d D r) (separated u r) s

theorem window (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s c : ℝ) :
    let F := Freq d D
    let a := (1+ExchangeRead.contrast F (band d r) s)/2
    let T := Epoch.detector F (BandClock.source p q) s
    (Effect T ∧ Epoch.Admissible (H d D) F T ∧
      ∀ t f, ExchangeRead.win T F (band d r) t s f = a) ∧
    ∀ M : Operator (Site d × Site d), Effect M →
      ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
        ExchangeRead.fair M F (band d r) t s ≤ a ∧
        ∃ f, ExchangeRead.win M F (band d r) t s f ≤ a := by
  obtain ⟨a,b,_⟩ := package (p.trans_le q) u (lt_add_one (size d D))
  have h := BandClock.source p q
  dsimp only
  rw [← value u p q s]
  exact ⟨(Epoch.minimax h (stationary d D r) (Freq d D) s c).1,
    fun _ e => EpochPeriod.interval a (by omega) b h s c e⟩

end ClockNetwork.QuadraticLadder
