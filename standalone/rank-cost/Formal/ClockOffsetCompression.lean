import Formal.ClockOffsetPort

/-!
Compression of every ready source operator gives exactly
two fifths of the original one. This verifies the readiness
condition over the entire common kernel, including cross terms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X)
variable (i : Bool) (M : Operator (ZMod d)) (u v : Space d X → ℂ)

def onPort (u v : Space d X → ℂ) (l : Flags) (y : ZMod d) :=
  ∑ k, dot (port u i l y k) (M (port v i l y k))

def localForm (u v : Space d X → ℂ) :=
  ∑ l, if ready i l then ∑ y, onPort i M u v l y else 0

variable (z w : Policy d)

theorem localized (l : Flags) (y : ZMod d) (h : ready i l) :
    onPort i M (encode A B z) (encode A B w) l y =
      if valid l then dot (line z i y) (M (line w i y)) / 5 else 0 := by
  have g (k : Device d X) := private_wire A B i l y z k h
  have b (k : Device d X) := private_wire A B i l y w k h
  have scalar (c : ℂ) (a b : Source d) :
      dot (c • a) (M (c • b)) = ↑(Complex.normSq c) * dot a (M b) := by
    rw [map_smul,Selection.dot_scale_l,Selection.dot_scale_r,← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self]
  simp only [onPort,g,b,scalar,map_mul,amp_unit,← sum_mul,← Complex.ofReal_sum,← mul_sum]
  rw [show ∑ k, Complex.normSq (answer A B (arrange i 0 y) l k) = _ from
    answer_mass A B _ l]
  split <;> push_cast <;> ring

theorem compressed :
    localForm i M (encode A B z) (encode A B w) =
      (2/5 : ℂ) * ∑ y, dot (line z i y) (M (line w i y)) := by
  have a (l : Flags) :
      (if ready i l then ∑ y, onPort i M (encode A B z) (encode A B w) l y else 0) =
      if ready i l then
        (if valid l then (∑ y, dot (line z i y) (M (line w i y)))/5 else 0) else 0 := by
    split
    next h =>
      simp only [localized A B i M z w l _ h]
      by_cases t : valid l <;> simp [t,← sum_div]
    rfl
  rw [localForm]
  simp only [a,ready_count]
  ring

theorem ready_identity : localForm i 1 (encode A B z) (encode A B w) = (2/5:ℂ) * dot z w := by
  rw [compressed,dot,Fintype.sum_prod_type]
  congr 1
  simp only [Module.End.one_apply,dot,line]
  cases i
  · rfl
  exact sum_comm

end ClockNetwork.Offset
