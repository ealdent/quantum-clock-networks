import Formal.ClockDateEdgesError

/-!
A stationary clock with exactly the requested total overlap. The same sharp measurement simultaneously realizes the unrestricted and conserving optima and equalizes the errors across all dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

def input (n : ℕ) (x : ℝ) := clock (0 : Fin (n+1)) (small n x) (special n x)
def dates (n : ℕ) (x : ℝ) := orbit (0 : Fin (n+1)) (small n x) (special n x)
def read (n : ℕ) := meter (basis (n+1)) 0
def energy (n : ℕ) := BandClock.total (n+1)

theorem first (n : ℕ) (x : ℝ) (i : Fin (n+1)) :
    dates n x i = ExchangeRead.shifted (localClock (n+1)) (input n x) (DatePrecision.date i) :=
  rfl

theorem physical (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    State (input n x) ∧ ExchangeRead.Stationary (energy n) (input n x) ∧
    ∀ i, State (dates n x i) ∧ Flat 1 (dates n x i) ∧
      ExchangeRead.Stationary (energy n) (dates n x i) := by
  have t := (amplitudes p a b).1
  refine ⟨normalized _ t,stationary _ _ _,fun i => ?_⟩
  have g : ExchangeRead.Stationary (energy n) (dates n x i) :=
    ExchangeRead.fixed_rotate (stationary _ _ _) _
  refine ⟨?_,?_,g⟩
  · rw [dates,orbit_eq]
    exact state (dials _) (by rwa [Fintype.card_fin]) i
  · rw [dates,orbit_eq]
    exact flat (dials _) (by rwa [Fintype.card_fin]) i

theorem calibrated (n : ℕ) :
    Legal (energy n) (read n) ∧ ∀ i, Storage.Sharp (read n i) := by
  have h := dials (0 : Fin (n+1))
  exact ⟨legal h (fun _ => ExchangeRead.fixed_rotate (BandClock.stationary _ _) _) 0,
    sharp h 0⟩

theorem fixed_sum (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    TickLimit.cross (dates n x) = x^2 := by
  have t := (amplitudes p a b).1
  rw [dates,orbit_eq,overlap (dials (0:Fin (n+1))) (by rwa [Fintype.card_fin]),
    Fintype.card_fin,Nat.cast_add,Nat.cast_one,arithmetic p a b]

theorem optimum_clock (p : 0 < n) (a : -1 ≤ x) (b : x < n)
    {L : (Fin (n+1) → Operator (Site (n+1))) → Prop} (l : L (read n)) :
    best (dates n x) L = result n x := by
  obtain ⟨t,u⟩ := amplitudes p a b
  rw [dates,orbit_eq,← price p a b]
  have w := optimum (dials (0 : Fin (n+1)))
    (u:=small n x) (v:=special n x) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) 0 (L:=L) l
  rwa [Fintype.card_fin] at w

theorem equal (p : 0 < n) (a : -1 ≤ x) (b : x < n) (i : Fin (n+1)) :
    ((n:ℝ)+1)*DateReader.mistake (read n) (dates n x) i = result n x := by
  rw [DateReader.mistake,dates,orbit_eq,read,single (dials _),Fintype.card_fin,← price p a b,
    cost,Nat.cast_add,Nat.cast_one]

end ClockNetwork.DateEdges
