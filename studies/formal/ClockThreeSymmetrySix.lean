import Formal.ClockThreeSymmetryDouble

/-!
The three-port case of Schur–Weyl duality for all finite dimensions. The six permutations span, even when their coefficients cease to be unique.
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

theorem small (h : Invariant R) (n : i ≠ j) (cover : ∀ k, k=i ∨ k=j) :
    Spanned R := by
  let b := R (one i j) (two i j)
  let c := R (two i j) (one i j)
  let a := R (one i j) (one i j) + R (two i j) (two i j) + b + c - R (flat i) (flat i)
  let v := R (one i j) (one i j) - a
  let w := R (two i j) (two i j) - a
  refine ⟨a,b,c,0,v,w,sub_eq_zero.mp ?_⟩
  apply double (subtract h (formed Z _ _ _ _ _ _)) n cover <;>
    simp [form,flat,v,w,a,b,c,one,two,turn,last,outer,relabel,
      CycleProbe.twice,CycleProbe.cycle,n,n.symm]
  ring

theorem tiny (R : Mat (Three Z)) [Subsingleton Z] : Spanned R := by
  cases isEmpty_or_nonempty Z with
  | inl e =>
    refine ⟨0,0,0,0,0,0,?_⟩
    ext x
    exact isEmptyElim x.2
  | inr e =>
    obtain ⟨i⟩ := e
    refine ⟨R (flat i) (flat i),0,0,0,0,0,?_⟩
    ext x y
    rw [Subsingleton.elim x (flat i),Subsingleton.elim y (flat i)]
    simp [form]

theorem six (h : Invariant R) : Spanned R := by
  cases subsingleton_or_nontrivial Z with
  | inl _ => exact tiny R
  | inr e =>
    obtain ⟨i,j,p⟩ := exists_pair_ne Z
    by_cases g : ∀ k, k=i ∨ k=j
    · exact small h p g
    push_neg at g
    obtain ⟨k,u,v⟩ := g
    exact large h p u.symm v.symm

theorem iff_six : Invariant R ↔ Spanned R := by
  refine ⟨six,?_⟩
  rintro ⟨a,b,c,u,v,w,rfl⟩
  exact formed Z a b c u v w

end ClockNetwork.ThreeSymmetry
