import Formal.ClockWitnessOutcome

/-!
Sum the diagonal response of the two clocks. The diagonal
inside their chosen families is counted fully. Every state
with either side outside receives the chance rate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (u : X × X → ℂ)

def agreement := (∑ t, response A B t t u).re
def common := weight ((togetherFamily A B).coefficients u)
def selected := weight ((grid A B).coefficients u)
def included := ∑ j, weight (row B u j)

omit [NeZero d] in
theorem coefficient (i j : ZMod d) :
    dot (A.vec i) (row B u j) = dot (pairWave (A.vec i) (B.vec j)) u := by
  rw [row,right_sum,dot,Fintype.sum_prod_type,sum_comm (f:=fun x y =>
    conj (pairWave (A.vec i) (B.vec j) (x,y))*u (x,y))]
  refine sum_congr rfl fun y _ => ?_
  rw [dot,mul_sum]
  exact sum_congr rfl fun x _ => by simp only [column,pairWave,map_mul]; ring

theorem included_sum :
    ∑ i, ∑ j, subtotal A B i u j = (included B u:ℂ) := by
  rw [sum_comm,included,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [subtotal,A.detector.total,dot_self]

theorem column_sum :
    ∑ i, ∑ y, A.detector.effect i (column u y) (column u y) = (weight u:ℂ) := by
  rw [sum_comm,weight,Fintype.sum_prod_type,sum_comm (f:=fun x y => Complex.normSq (u (x,y))),
    Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [A.detector.total,dot_self];rfl

theorem squares : (∑ i, weight (A.coefficients (row B u i))) = selected A B u := by
  rw [selected,weight,Fintype.sum_prod_type,sum_comm
    (f:=fun x y => Complex.normSq ((grid A B).coefficients u (x,y)))]
  simp only [weight,Family.coefficients,coefficient,grid]

theorem subtotal_one (i : ZMod d) :
    subtotal A B i u i = (↑(Complex.normSq ((togetherFamily A B).coefficients u i)):ℂ) +
      ((weight (row B u i):ℂ) - weight (A.coefficients (row B u i))) / (d:ℂ) := by
  change A.element i _ _ = _
  rw [Family.element,dot_self,dot_self,← dual (A.vec i) (row B u i),coefficient,
    ← Complex.normSq_eq_conj_mul_self]
  rfl

theorem table :
    agreement A B u = common A B u + (weight u - selected A B u) / d := by
  have s : ∑ i, response A B i i u =
      (↑(common A B u + (weight u - selected A B u) / d):ℂ) := by
    simp only [joint,sum_add_distrib,← sum_div,sum_sub_distrib,included_sum,column_sum]
    simp only [subtotal_one,sum_add_distrib,← sum_div,sum_sub_distrib,← Complex.ofReal_sum,
      squares]
    change ↑(common A B u) + (↑(included B u) - ↑(selected A B u)) / (d:ℂ) + _ = _
    push_cast
    ring
  rw [agreement,s,Complex.ofReal_re]

end ClockNetwork.Witness
