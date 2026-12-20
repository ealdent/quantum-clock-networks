import Formal.ClockSpreadPairSpectrum

/-!
An explicit bijection assigns the two ends of a sorted list to opposite sides of each pair. An odd middle index is left alone.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

abbrev Half (d : ℕ) := Fin (d/2)
abbrev Spare (d : ℕ) := Fin (d%2)
abbrev Space (d : ℕ) := (Fin 2 × Half d) ⊕ Spare d

def label (d : ℕ) : Space d → Fin d
  | .inl (i,j) => ⟨if i=0 then j.val else d-1-j.val,by split <;> omega⟩
  | .inr j => ⟨d/2,by have g : j.val < d%2 := j.isLt;omega⟩

theorem card (d : ℕ) : Fintype.card (Space d) = d := by
  simp [Space,Half,Spare];omega

theorem bijective (d : ℕ) : Function.Bijective (label d) := by
  rw [Fintype.bijective_iff_injective_and_card,card,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  rintro (⟨i,j⟩|x) (⟨k,l⟩|y) h
  · have p := congrArg Fin.val h
    fin_cases i <;> fin_cases k <;> simp [label,Fin.ext_iff] at p ⊢ <;> omega
  · have p := congrArg Fin.val h
    have v : y.val < d%2 := y.isLt
    fin_cases i <;> simp [label] at p <;> omega
  · have p := congrArg Fin.val h
    have v : x.val < d%2 := x.isLt
    fin_cases k <;> simp [label] at p <;> omega
  exact congrArg Sum.inr (Fin.ext (by omega))

def arrange (d : ℕ) : Space d ≃ Fin d := Equiv.ofBijective (label d) (bijective d)

def field (d : ℕ) : Space d → ℝ
  | .inl (i,_) => energy i
  | .inr _ => 0

def bands (d : ℕ) (α : ℕ → ℝ) (i : Half d) :=
  blend (α i.val) (α (d-1-i.val)) base

def spectrum (d : ℕ) (α : ℕ → ℝ) (i : Half d) :=
  seed (α i.val) (α (d-1-i.val))

def middle (d : ℕ) (α : ℕ → ℝ) : Mat (Spare d) :=
  Matrix.diagonal fun _ => (α (d/2):ℂ)

end ClockNetwork.SpreadPair
