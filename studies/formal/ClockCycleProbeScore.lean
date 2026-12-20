import Formal.ClockCycleProbeRoot

/-!
Binary orientation with equal priors. The signed imaginary part decides which of the two nontrivial sectors to call forward.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def score (T : Operator (Three Z)) (A B C : Mat Z) :=
  (probability T (copies A B C) + 1 - probability T (copies C B A)) / 2

def pick (A B C : Mat Z) : ℂ :=
  if 0 ≤ (phase A B C).im then conj omega else omega

def value (A B C : Mat Z) := 1/2 + |(phase A B C).im|/Real.sqrt 3

theorem opposite (h : State A) (g : State B) (k : State C) (a : ℂ) :
    read a C B A = read (conj a) A B C := by
  rw [chance k g h,chance h g k,reverse h.positive.isHermitian g.positive.isHermitian
    k.positive.isHermitian,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_re,
    Complex.conj_im,Complex.conj_im]
  ring

theorem constant (h : State A) (g : State B) (k : State C) (a : ℂ)
    (z : (phase A B C).im = 0) :
    read a C B A = read a A B C := by
  rw [opposite h g k,chance h g k,chance h g k,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,z]
  ring

theorem selected (A B C : Mat Z) : Root (pick A B C) := by
  rw [pick];split
  · exact other
  · exact primitive

theorem oriented (h : State A) (g : State B) (k : State C) :
    score (test Z (pick A B C)) A B C = value A B C := by
  change (read _ _ _ _ + 1 - read _ _ _ _) / 2 = _
  rw [opposite h g k,value,pick]
  have s : 0 < Real.sqrt 3 := by positivity
  have t := imaginary h g k
  split
  next p =>
    rw [starRingEnd_self_apply,abs_of_nonneg p]
    field_simp
    linarith
  next p =>
    rw [abs_of_neg (lt_of_not_ge p)]
    field_simp
    linarith

theorem same (u : U.conjTranspose * U = 1) (h : State A) (g : State B) (k : State C) (a : ℂ) :
    score (test Z a) (changeBasis U A) (changeBasis U B) (changeBasis U C) =
      score (test Z a) A B C := by
  change (read a _ _ _ + 1 - read a _ _ _) / 2 = (read a _ _ _ + 1 - read a _ _ _)/2
  rw [unchanged h g k u,unchanged k g h u]

end ClockNetwork.CycleProbe
