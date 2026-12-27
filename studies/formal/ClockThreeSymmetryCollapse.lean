import Formal.ClockThreeSymmetryMixer

/-!
A unitary mixer followed by deletion and diagonal rescaling gives the substitution of one basis letter by another. This algebraic identity does not posit a nonunitary physical evolution.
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

def merge (i j x : Z) := if x = i then j else x

def coeff (i j x : Z) : ℂ :=
  if x = i then 4*Complex.I/5 else if x = j then 3/5 else 3/5 + 4*Complex.I/5

omit [Fintype Z] in
theorem live (i j x : Z) : coeff i j x ≠ 0 := by
  unfold coeff
  split_ifs
  · exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
  · norm_num
  intro h
  have a := congrArg Complex.re h
  norm_num [Complex.div_re] at a

omit [Fintype Z] in
theorem reduced (p : i ≠ j) (x y : Z) :
    mix i j x y * (if y=i then 0 else 1) = coeff i j x * relabel (merge i j) x y := by
  by_cases u : x=i
  · subst x
    by_cases v : y=i
    · subst y;simp [coeff,relabel,merge,p.symm]
    simp [mix,flip,relabel,merge,coeff,v,Ne.symm v]
  by_cases w : x=j
  · subst x
    by_cases v : y=i
    · subst y;simp [coeff,relabel,merge,p.symm]
    simp [mix,Matrix.one_apply,flip,relabel,merge,coeff,v,Ne.symm v,u]
  by_cases v : y=x
  · subst y
    simp [mix,flip,relabel,merge,coeff,u,w,
      Equiv.swap_apply_of_ne_of_ne u w]
  simp [mix,flip,relabel,merge,coeff,u,w,
    Equiv.swap_apply_of_ne_of_ne u w,Ne.symm v]

theorem collapse (p : i ≠ j) (h : Invariant R) :
    Commute (relabel (map3 (merge i j))) R := by
  have e : relabel (merge i j) =
      Matrix.diagonal (fun x => (coeff i j x)⁻¹) *
        (mix i j * Matrix.diagonal (fun y => if y=i then 0 else 1)) := by
    ext x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,reduced p,← mul_assoc,inv_mul_cancel₀ (live i j x),
      one_mul]
  rw [lifted,e]
  exact product (diagonal h _) (product (means h (mixing i j)) (diagonal h _))

end ClockNetwork.ThreeSymmetry
