import Formal.ClockThreeSymmetryBlock

/-!
In dimension two, one constant entry and a two by two corner determine the full commuting matrix. Exchanging labels also handles the complementary orbit.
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

theorem corner (h : Invariant R) (n : i ≠ j) (e : R (flat i) (flat i) = 0)
    (a : R (one i j) (one i j) = 0) (b : R (one i j) (two i j) = 0)
    (c : R (two i j) (one i j) = 0) (d : R (two i j) (two i j) = 0)
    (p : InBlock i j x) : EmptyRow R x := by
  have t := UnitaryAverage.adjoint (actions Z) h
  have g : R.conjTranspose (flat i) (flat i) = 0 := by simp [e]
  have u := fill t n g (x:=one i j) (Or.inl rfl) (by simp [a]) (by simp [c])
  have v := fill t n g (x:=two i j) (Or.inr (Or.inl rfl)) (by simp [b]) (by simp [d])
  apply fill h n e p
  · simpa using u x
  · simpa using v x

theorem double (h : Invariant R) (n : i ≠ j) (cover : ∀ k, k=i ∨ k=j)
    (e : R (flat i) (flat i) = 0)
    (a : R (one i j) (one i j) = 0) (b : R (one i j) (two i j) = 0)
    (c : R (two i j) (one i j) = 0) (d : R (two i j) (two i j) = 0) :
    R = 0 := by
  have o := alone h e
  have l := corner h n e a b c d (x:=one i j) (Or.inl rfl)
  have m := corner h n e a b c d (x:=two i j) (Or.inr (Or.inl rfl))
  have r := corner h n e a b c d (x:=three i j) (Or.inr (Or.inr rfl))
  have l' := send h l (Equiv.swap i j)
  have m' := send h m (Equiv.swap i j)
  have r' := send h r (Equiv.swap i j)
  have o' := send h o (Equiv.swap i j)
  simp only [map3,Prod.map,Equiv.swap_apply_left,Equiv.swap_apply_right,flat,one,two,three]
    at l m r o l' m' r' o'
  ext ⟨⟨s,t⟩,u⟩ y
  rcases cover s with rfl|rfl <;> rcases cover t with rfl|rfl <;>
    rcases cover u with rfl|rfl <;>
    first | exact l y | exact m y | exact r y | exact o y | exact l' y | exact m' y |
      exact r' y | exact o' y

end ClockNetwork.ThreeSymmetry
