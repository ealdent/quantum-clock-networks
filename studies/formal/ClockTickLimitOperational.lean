import Formal.ClockTickLimitMeter

/-!
Equivalence with a calibrated, energy-conserving clock measurement at the population threshold. The arbitrary competing POVM need not be sharp or conserve anything.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def Calibrated (H : Z → ℝ) (U : I → Mat Z) :=
  ∃ M, Reads M U ∧ ∀ i, Storage.Sharp (M i) ∧ Commute (Epoch.law H) (mat (M i))

theorem upgrade (p : 0 < Fintype.card I) (h : Readings ρ U)
    (s : ∀ i, ExchangeRead.Stationary H (U i))
    (v : purity ρ ≤ (Fintype.card I:ℝ)*diagonalMass ρ) :
    (Apart U ↔ ∃ M, Reads M U) ∧ (Apart U ↔ Calibrated H U) := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp p
  constructor
  · exact ⟨fun g => ⟨reader U o,reads h g (tight h g v) o⟩,
      fun ⟨_,j⟩ => apart h j⟩
  exact ⟨fun g => ⟨reader U o,reads h g (tight h g v) o,
    fun i => ⟨sharp_reader h g (tight h g v) o i,conserves s o i⟩⟩,fun ⟨_,j,_⟩ => apart h j⟩

def list (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) : Fin m → Mat Z :=
  ExchangeLimit.date F ρ s

theorem schedule (h : State ρ) (F : Z → ℝ) (s : ℝ) (m : ℕ) :
    Readings ρ (list m F ρ s) :=
  shift_list h (fun k : Fin m => ExchangeRead.phase F (2*k.val*s))
    (fun _ _ => ToneRead.unit _)

theorem clock (h : State ρ) (c : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ)
    (p : 0 < m) (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    let U := list m F ρ s
    let sharp := ExchangeRead.contrast F ρ s = purity ρ * PhaseCircle.constant m
    (sharp ↔ ∃ M, Reads M U) ∧ (sharp ↔ Calibrated H U) := by
  have k : ∀ i, ExchangeRead.Stationary H (list m F ρ s i) :=
    fun _ => ExchangeRead.fixed_rotate c _
  have b := upgrade (by rwa [Fintype.card_fin]) (schedule h F s m) k
    (by rwa [Fintype.card_fin])
  have e := ExchangeLimit.ideal h F s p u
  exact ⟨e.trans b.1,e.trans b.2⟩

theorem arbitrary (p : 0 < Fintype.card I) (h : State ρ)
    (z : I → Z → ℂ) (u : ∀ i, UnitPhases (z i))
    (g : Reads M (fun i => rotate (z i) ρ)) :
    (Fintype.card I:ℝ)*diagonalMass ρ ≤ purity ρ :=
  necessary p (shift_list h z u) g

end ClockNetwork.TickLimit
