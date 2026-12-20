import Formal.ClockFiveDatesResponse

/-!
Two overlapping three-cycles on five ports. The first touches 0,1,2 and the second 2,3,4. Both conserve the sum of any common single-port energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

local instance (priority := 2000) (Y X : Type) : DecidableEq (Y → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem third (X : Type) [Fintype X] {p : Equiv.Perm Y} (k : ∀ i, p (p (p i)) = i) :
    Third (shuffle X p) := by
  have r : shuffle X p * shuffle X p * shuffle X p = 1 := by
    ext a b
    have w : ((a ∘ p) ∘ p) ∘ p = a := by funext i; simp only [Function.comp_apply,k]
    rw [mul_assoc,RayFrame.shuffle,UnitaryAverage.row,UnitaryAverage.row,Matrix.one_apply]
    simp only [UnitaryAverage.relabel,w]
  have e : shuffle X p * (shuffle X p)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (RayFrame.moves X p)
  exact ⟨r,by
    calc
      _ = (shuffle X p * shuffle X p * shuffle X p) * (shuffle X p)ᴴ := by rw [r,one_mul]
      _ = _ := by rw [mul_assoc,e,mul_one]⟩

def first : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,3,4]
  invFun := ![1,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def second : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,2,3]
  invFun := ![0,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

def initial (X : Type) := shuffle X first
def follow (X : Type) := shuffle X second

theorem left_cycle (X : Type) [Fintype X] : Third (initial X) :=
  third X (p:=first) (by intro i; fin_cases i <;> rfl)

theorem right_cycle (X : Type) [Fintype X] : Third (follow X) :=
  third X (p:=second) (by intro i; fin_cases i <;> rfl)

def test (X : Type) [Fintype X] := op (sequel (initial X) (follow X))

theorem allowed (X : Type) [Fintype X] : Fits (test X) := by
  refine ⟨valid (left_cycle X) (right_cycle X),fun F => ?_⟩
  rw [test,BinarySign.matrix]
  exact lawful (Epoch.diagonal_law (RayFrame.fixed F first)) (Epoch.diagonal_law (RayFrame.fixed F second))

end ClockNetwork.FiveDates
