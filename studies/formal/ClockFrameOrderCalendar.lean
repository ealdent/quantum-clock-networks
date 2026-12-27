import Formal.ClockFrameOrderProducts

/-!
The test of the sign of a population bias is minimax. In contrast, on a single such calendar reversal is exactly indistinguishable in the worst common frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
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
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}

open DateEdges (dates)
variable {n : ℕ} {t : ℝ} {o p r : Fin (n+1)}

theorem reversal (h : State A) (g : State B) (k : State C)
    (e : (A*B).trace = (B*C).trace) :
    Exact (copies A B C) (copies C B A) (CycleProbe.value A B C) := by
  have p := products h g k k g h (e.trans (Matrix.trace_mul_comm ..))
    (e.symm.trans (Matrix.trace_mul_comm ..)) (Matrix.trace_mul_comm ..)
  rw [CycleProbe.reverse h.positive.isHermitian g.positive.isHermitian k.positive.isHermitian,
    imaginary_axis] at p
  exact p

def triple (n : ℕ) (t : ℝ) (o p r : Fin (n+1)) :=
  copies (dates n t o) (dates n t p) (dates n t r)

theorem sign (h : 1 < n) (a : 0 < t) (b : t ≤ 1)
    (e : o ≠ p) (f : p ≠ r) (g : r ≠ o) :
    Exact (triple n t o p r) (triple n (-t) o p r) (1/2+2*(DateTriple.factor n t)^3/3) := by
  have s : 0 < n := by omega
  obtain ⟨⟨a₁,b₁⟩,⟨a₂,b₂⟩⟩ := DateTriple.signs h a b
  have m := (DateEdges.physical s a₁ b₁).2.2
  have q := (DateEdges.physical s a₂ b₂).2.2
  have u := products (m o).1 (m p).1 (m r).1 (q o).1 (q p).1 (q r).1
    (DateTriple.identical h a b e).1 (DateTriple.identical h a b f).1
    (DateTriple.identical h a b g.symm).1
  have y := DateTriple.positive s a
  rw [CycleProbe.phase,CycleProbe.phase,DateTriple.triangle s a₁ b₁ e f g,
    (DateTriple.triangle s a₂ b₂ e f g),DateTriple.odd,← Complex.ofReal_sub,
    real_axis,show (DateTriple.factor n t)^3 - (-DateTriple.factor n t)^3 =
      2*(DateTriple.factor n t)^3 by ring,abs_of_pos (by positivity)] at u
  exact u

theorem neutral (h : 0 < n) (a : -1 ≤ t) (b : t < n) (e : o ≠ p) (f : p ≠ r) (g : r ≠ o) :
    Exact (triple n t o p r) (triple n t r p o) (1/2) := by
  have m := (DateEdges.physical h a b).2.2
  have u := reversal (m o).1 (m p).1 (m r).1
    ((DateTriple.pair h a b e).trans (DateTriple.pair h a b f).symm)
  rw [CycleProbe.value,CycleProbe.phase,DateTriple.triangle h a b e f g,
    Complex.ofReal_im,abs_zero,zero_div,add_zero] at u
  exact u

end ClockNetwork.FrameOrder
