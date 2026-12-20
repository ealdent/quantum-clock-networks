import Formal.ClockCycleMaximumBounds

/-!
When the three swap expectations agree the contrast kills every transposition. In dimension two its real cycle component also vanishes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

structure Matched (D : Mat (Three Z)) : Prop where
  herm : D.IsHermitian
  zero : D.trace = 0
  ab : (relabel first * D).trace = 0
  bc : (relabel last * D).trace = 0
  ac : (relabel outer * D).trace = 0

def gap (D : Mat (Three Z)) (z : ℂ) := (channel3 Z z * D).trace.re

theorem gaps (h : Matched D) :
    gap D 1 + gap D omega + gap D (conj omega) = 0 := by
  rw [gap,gap,gap,← Complex.add_re,← Complex.add_re,← Matrix.trace_add,← Matrix.trace_add,
    ← add_mul,← add_mul,complete,one_mul,h.zero,Complex.zero_re]

theorem no_third (n : ∀ i j k : Z, i=j ∨ i=k ∨ j=k) :
    (1 : Mat (Three Z)) + cycle Z + cycle Z * cycle Z =
      relabel first + relabel last + relabel outer := by
  ext ⟨⟨i,j⟩,k⟩ y
  rcases n i j k with rfl|rfl|rfl <;>
    simp only [Matrix.add_apply,Matrix.one_apply,CycleProbe.twice,CycleProbe.cycle,
      relabel,ThreeSymmetry.first,ThreeSymmetry.last,ThreeSymmetry.outer,turn] <;>
    split_ifs <;> norm_num

theorem need_three (h : Matched D) (p : gap D 1 ≠ 0) :
    ∃ i j k : Z, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra! e
  apply p
  have g : ∀ i j k : Z, i=j ∨ i=k ∨ j=k := by
    intro i j k
    by_cases u : i=j
    · exact Or.inl u
    by_cases v : i=k
    · exact Or.inr (Or.inl v)
    exact Or.inr (Or.inr (e i j k u v))
  rw [gap,channel3,map_one,one_smul,one_smul,no_third g,Matrix.smul_mul,Matrix.trace_smul,
    add_mul,add_mul,Matrix.trace_add,Matrix.trace_add,h.ab,h.bc,h.ac,add_zero,add_zero,
    smul_zero,Complex.zero_re]

theorem need_two (h : Matched D) {z : ℂ} (p : gap D z ≠ 0) : ∃ i j : Z, i ≠ j := by
  by_contra! e
  haveI : Subsingleton Z := ⟨e⟩
  have t : D = 0 := by
    ext x y
    have q : D.trace = D x x := Fintype.sum_subsingleton _ x
    rw [← Subsingleton.elim x y,← q,h.zero];rfl
  exact p (by simp [gap,t])

end ClockNetwork.CycleMaximum
