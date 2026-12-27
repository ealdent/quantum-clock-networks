import Formal.ClockFrameShellFrame

/-!
When the local generator takes values zero and one, one complementary qubit suffices. The matched words exhaust the total-energy-one shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def Binary (F : X → ℝ) := ∀ i, F i = 0 ∨ F i = 1

abbrev Lab (X : Type) := X × Fin 2

def partner (F : X → ℝ) (i : X) : Fin 2 := if F i = 0 then 1 else 0

def word (F : X → ℝ) (i : X) : Lab X := (i,partner F i)

def left (F : X → ℝ) (x : Lab X) := F x.1

def energy (F : X → ℝ) (x : Lab X) := left F x + (x.2.val : ℝ)

def includeAt (F : X → ℝ) : Matrix (Lab X) X ℂ := fun x i => if x=word F i then 1 else 0

omit [Fintype X] in
theorem energy_one (p : Binary F) (x : Lab X) : energy F x = 1 ↔ x = word F x.1 := by
  obtain ⟨i,k⟩ := x
  rcases p i with h|h <;> fin_cases k <;> simp [energy,left,word,partner,h]

omit [Fintype X] in
theorem shell (p : Binary F) : Shell (includeAt F) (energy F) 1 := by
  intro y x t
  have g : y = word F x := Classical.byContradiction fun n => t (by simp [includeAt,n])
  rw [energy_one p,g];rfl

theorem encoded (F : X → ℝ) : Iso (includeAt F) := by
  rw [Iso]
  ext i j
  simp [Matrix.mul_apply,includeAt,word,Matrix.one_apply]
  split_ifs <;> simp_all

theorem entry (F : X → ℝ) (A : Mat X) (x y : Lab X) :
    send (includeAt F) A x y = if x=word F x.1 ∧ y=word F y.1 then A x.1 y.1 else 0 := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := y
  simp only [send,Matrix.mul_apply,Matrix.conjTranspose_apply,includeAt,word,Prod.mk.injEq]
  simp [ite_and,ite_mul,apply_ite (starRingEnd ℂ),mul_ite]
  split_ifs <;> rfl

end ClockNetwork.FrameShell
