import Formal.ClockFrameShellMatch

/-!
A total-energy-preserving physical change of basis acts on the whole matched shell by some logical change of basis, and every logical unitary is represented.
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

variable {L : Mat (Lab X)}

def Valid (F : X → ℝ) (L : Mat (Lab X)) :=
  BasisChange L ∧ Commute (Epoch.law (energy F)) L

def inner (F : X → ℝ) (L : Mat (Lab X)) : Mat X :=
  fun i j => L (word F i) (word F j)

theorem restriction (p : Binary F) (u : Valid F L) :
    L * includeAt F = includeAt F * inner F L := by
  ext x j
  have m : (L * includeAt F) x j = L x (word F j) := by
    simp [Matrix.mul_apply,includeAt]
  rw [m]
  by_cases e : x = word F x.1
  · rw [e]
    simp [Matrix.mul_apply,includeAt,word,inner,ite_and,ite_mul]
  have g : L x (word F j) = 0 := by
    by_contra f
    apply e
    rw [← energy_one p,Epoch.stationary u.2 _ _ f,energy_one p]
    rfl
  have k (i : X) : includeAt F x i = 0 := by
    have w : x ≠ word F i := fun a => e (by rw [a];rfl)
    simp [includeAt,w]
  rw [g,Matrix.mul_apply]
  simp [k]

theorem induced {M : Mat Y} (v : Iso V) (g : BasisChange M) (e : M * V = V * U) :
    BasisChange U := by
  have t := congrArg (fun D => Matrix.conjTranspose D * D) e
  have k : M.conjTranspose*M=1 := g
  have l : V.conjTranspose*V=1 := v
  dsimp only at t
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc M.conjTranspose,k,Matrix.one_mul,l,← Matrix.mul_assoc _ V,
    Matrix.mul_assoc _ V.conjTranspose,l,Matrix.mul_one] at t
  exact t.symm

theorem acted {M : Mat Y} (e : M * V = V * U) (A : Mat X) :
    changeBasis M (send V A) = send V (changeBasis U A) := by
  have p := congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at p
  rw [changeBasis,send,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  simp only [send,changeBasis,Matrix.mul_assoc,p]

theorem all (p : Binary F) (u : Valid F L) :
    BasisChange (inner F L) ∧ ∀ A, changeBasis L (send (includeAt F) A) =
      send (includeAt F) (changeBasis (inner F L) A) :=
  ⟨induced (encoded F) u.1 (restriction p u),acted (restriction p u)⟩

theorem any (p : Binary F) (u : BasisChange U) :
    Valid F (extension (includeAt F) U) :=
  ⟨extended (encoded F) u,law (shell p) U⟩

end ClockNetwork.FrameShell
