import Formal.ClockThreeSymmetryExpansion

/-!
With only two basis labels a repeated-letter orbit has three words. Collapsing its labels fixes the row sums, and adjoint symmetry fixes the column sums.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def flat (i : Z) : Three Z := ((i,i),i)
def one (i j : Z) : Three Z := ((j,i),i)
def two (i j : Z) : Three Z := ((i,j),i)
def three (i j : Z) : Three Z := ((i,i),j)

def InBlock (i j : Z) (x : Three Z) :=
  x = one i j ∨ x = two i j ∨ x = three i j

omit [Fintype Z] in
theorem stable (p : InBlock i j x) (e : Related x y) : InBlock i j y := by
  rcases p with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [InBlock,one,two,three,first,last,outer,turn]

omit [Fintype Z] in
theorem fall (p : InBlock i j x) : map3 (merge j i) x = flat i := by
  rcases p with rfl|rfl|rfl <;> simp [map3,Prod.map,merge,one,two,three,flat]

theorem alone (h : Invariant R) (e : R (flat i) (flat i) = 0) :
    EmptyRow R (flat i) := by
  intro y
  by_contra t
  have d : y=flat i := by
    rcases support h t with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact t (d ▸ e)

theorem fill (h : Invariant R) (n : i ≠ j) (e : R (flat i) (flat i) = 0)
    (p : InBlock i j x) (a : R x (one i j) = 0) (b : R x (two i j) = 0) :
    EmptyRow R x := by
  intro y
  by_contra r
  have u : ∀ z, R x z ≠ 0 → z = three i j := by
    intro z g
    rcases stable p (support h g) with d|d|d
    · exact False.elim (g (d ▸ a))
    · exact False.elim (g (d ▸ b))
    exact d
  have w := congrArg (fun M : Mat (Three Z) => M x (flat i)) (collapse n.symm h).eq
  dsimp only at w
  rw [UnitaryAverage.row,fall p,e,Matrix.mul_apply,sum_eq_single_of_mem y (mem_univ y)] at w
  · apply r
    rw [relabel,fall (stable p (support h r)),if_pos rfl,mul_one] at w
    exact w.symm
  intro z _ m
  have t : R x z = 0 := Classical.byContradiction fun f => m ((u z f).trans (u y r).symm)
  rw [t,zero_mul]

end ClockNetwork.ThreeSymmetry
