import Formal.ClockUnitaryAverageActions

/-!
Simultaneous permutations of the alphabet act on every port. A matrix commuting with relabeling has constant entries along its orbits.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

def relabel (f : Z → Z) : Mat Z := fun x y => if f x = y then 1 else 0

theorem row (f : Z → Z) (A : Mat Z) (x y : Z) :
    (relabel f * A) x y = A (f x) y := by
  simp [Matrix.mul_apply,relabel]

theorem column {f : Z → Z} (p : Function.Injective f) (A : Mat Z) (x y : Z) :
    (A * relabel f) x (f y) = A x y := by
  simp [Matrix.mul_apply,relabel,p.eq_iff]

theorem permutation {f : Z → Z} (p : Function.Injective f) : BasisChange (relabel f) := by
  rw [BasisChange,Matrix.mul_eq_one_comm]
  ext x y
  rw [row,Matrix.conjTranspose_apply]
  simp [relabel,p.eq_iff,Matrix.one_apply,eq_comm]

theorem equivariant {f : Z → Z} (p : Function.Injective f) (h : Commute (relabel f) A)
    (x y : Z) : A (f x) (f y) = A x y := by
  rw [← row f A x (f y),h.eq,column p]

omit [Fintype Z] [Fintype Y] in
theorem together (f : Z → Z) (g : Y → Y) :
    relabel (Prod.map f g) = relabel f ⊗ₖ relabel g := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : f i=k <;> by_cases b : g j=l <;>
    simp [relabel,Prod.map,a,b]

theorem diagonal [DecidableEq Z] {d : Z → ℂ} {x y : Z}
    (h : Commute (Matrix.diagonal d) A) (g : A x y ≠ 0) : d x = d y := by
  have t := congrArg (fun R : Mat Z => R x y) h.eq
  dsimp only at t
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (A x y)] at t
  exact mul_right_cancel₀ g t

end ClockNetwork.UnitaryAverage
