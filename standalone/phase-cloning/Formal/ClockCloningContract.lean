import Formal.ClockCloningRecover

/-!
Distinct input energies never feed the same output basis pair within one branch. Thus the column bounds check trace nonincrease on every input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

variable (b : Bool)

theorem isolated_in (j k i : ZMod d) (t : i ≠ (k-tag d b)+j) :
    place d a b i j k = 0 := by
  rw [place,if_neg]
  intro g
  apply t
  rw [g,add_sub_cancel_right,sub_add_cancel]

theorem diagonal (u : Row d) (j k : ZMod d) :
    Complex.normSq (applyMap (place d a b) u j k) =
      ∑ i, Complex.normSq (place d a b i j k) * Complex.normSq (u i) := by
  unfold applyMap
  rw [sum_eq_single_of_mem ((k-tag d b)+j) (mem_univ _),
      sum_eq_single_of_mem ((k-tag d b)+j) (mem_univ _),map_mul]
  · intro i _ t
    rw [isolated_in b _ _ _ t,map_zero,zero_mul]
  intro i _ t
  rw [isolated_in b _ _ _ t,zero_mul]

theorem output_load (u : Row d) :
    normOut (place d a b) u = ∑ i, (filters d a b).load i * Complex.normSq (u i) := by
  simp only [normOut,diagonal,← loads,column,sum_mul]
  rw [sum_comm (s:=univ) (f:=fun i k => ∑ j, Complex.normSq (place d a b i j k) * _)]
  exact sum_congr rfl fun k _ => sum_comm

theorem contract (h : 0 ≤ a) : Contractive (place d a) := by
  intro u
  simp only [output_load]
  rw [sum_comm,weight]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (valid h i)

theorem constant_success (h : 0 ≤ a) (z : Circle) :
    ∑ b, normOut (place d a b) (input d z) = Cloning.success d a := by
  simp only [output_load,uniform_input,← sum_mul,Piece.sum_load]
  change Ensemble.amount (filters d a) * _ = _
  rw [size_formula h,success]
  ring

end ClockNetwork.Cloning
