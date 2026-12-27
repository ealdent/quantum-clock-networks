import Formal.ClockThreeSymmetryPorts

/-!
A fourth-root phase counts each basis letter with multiplicity. Thus a nonzero matrix entry must connect two port permutations of one triple.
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

open ExchangeRead (color spot)

def tint (i : Z) (x : Three Z) := color i x.1 * spot i x.2

def Related (x y : Three Z) := y = x ∨ y = turn x ∨ y = turn (turn x) ∨
    y = first x ∨ y = last x ∨ y = outer x

theorem colors (h : Invariant R) (p : R x y ≠ 0) (i : Z) : tint i x = tint i y := by
  have m : Matrix.diagonal (tint i) ∈ group Z := by
    refine ⟨_,UnitaryAverage.phase i,?_⟩
    rw [parallel,copies,Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]
    rfl
  exact UnitaryAverage.diagonal (h _ m) p

omit [Fintype Z] in
theorem missing (i : Z) (x : Three Z) :
    tint i x = 1 ↔ i ≠ x.1.1 ∧ i ≠ x.1.2 ∧ i ≠ x.2 := by
  unfold tint color ExchangeRead.tag spot
  split_ifs <;> norm_num [*,Complex.ext_iff]

omit [Fintype Z] in
theorem same_last (h : ∀ i : Z, tint i x = tint i y) (p : x.2 = y.2) :
    x.1 = y.1 ∨ y.1 = x.1.swap := by
  by_contra! g
  obtain ⟨i,r⟩ := ExchangeRead.distinguish g.1 g.2
  have t := h i
  rw [tint,tint,p] at t
  exact r (mul_right_cancel₀ (by unfold spot;split_ifs <;> simp) t).symm

theorem support (h : Invariant R) (p : R x y ≠ 0) : Related x y := by
  have t := colors h p
  obtain ⟨⟨i,j⟩,k⟩ := x
  obtain ⟨⟨l,m⟩,n⟩ := y
  have g : k=l ∨ k=m ∨ k=n := by
    by_contra! a
    have e := (missing k ((l,m),n)).mpr a
    rw [← t,missing] at e
    exact e.2.2 rfl
  rcases g with rfl|rfl|rfl
  · have c := same_last (x:=((i,j),k)) (y:=((m,n),k))
      (fun r => by rw [t r];simp only [tint,color,ExchangeRead.tag];ring) rfl
    simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
    aesop
  · have c := same_last (x:=((i,j),k)) (y:=((l,n),k))
      (fun r => by rw [t r];simp only [tint,color,ExchangeRead.tag];ring) rfl
    simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
    aesop
  have c := same_last t rfl
  simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
  aesop

end ClockNetwork.ThreeSymmetry
