import Formal.ClockCycleMaximumMatched

/-!
For matching pairwise data the signed payoff of an invariant detector is a sum of three real numbers. Each term costs at most the positive part of the corresponding outcome difference.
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

variable {z : ℂ}

theorem reality (h : Matched D) (z : ℂ) :
    (channel3 Z z * D).trace.im = 0 := by
  have e : conj (channel3 Z z * D).trace = (channel3 Z z * D).trace := by
    rw [← Complex.star_def,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,h.herm.eq,
      (CycleProbe.symmetric Z z).eq,Matrix.trace_mul_comm]
  have p := congrArg Complex.im e
  rw [Complex.conj_im] at p
  linarith

theorem payoff (h : Matched D) (a b c u v w : ℂ) :
    (ThreeSymmetry.form Z a b c u v w * D).trace.re =
      (response a b c 1).re * gap D 1 +
      (response a b c omega).re * gap D omega +
      (response a b c (conj omega)).re * gap D (conj omega) := by
  rw [split,add_mul,Matrix.trace_add,polynomial,flips]
  simp only [add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,h.ab,h.bc,h.ac,
    add_zero,smul_eq_mul,Complex.add_re,Complex.mul_re,reality h,mul_zero,
    sub_zero,gap]

theorem limited (h : Matched D) (g : Valid (ThreeSymmetry.form Z a b c u v w))
    (r : IsRoot3 z) :
    (response a b c z).re * gap D z ≤ max (gap D z) 0 := by
  by_cases p : gap D z = 0
  · simp [p]
  have k : (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
    by_cases e : z = 1
    · subst z
      obtain ⟨i,j,k,s,t,f⟩ := need_three h p
      exact real g s t f
    obtain ⟨i,j,s⟩ := need_two h p
    exact nonreal r e g s
  rcases le_total 0 (gap D z) with l|l
  · exact (mul_le_of_le_one_left l k.2).trans (le_max_left ..)
  exact (mul_nonpos_of_nonneg_of_nonpos k.1 l).trans (le_max_right ..)

def advantage (D : Mat (Three Z)) :=
  max (gap D 1) 0 + max (gap D omega) 0 + max (gap D (conj omega)) 0

theorem upper (h : Matched D) (r : Invariant R) (g : Valid R) :
    (R*D).trace.re ≤ advantage D := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := ThreeSymmetry.six r
  rw [payoff h]
  exact add_le_add (add_le_add (limited h g CycleProbe.plain)
    (limited h g CycleProbe.primitive)) (limited h g CycleProbe.other)

end ClockNetwork.CycleMaximum
