import Formal.ClockOffsetKernel

/-!
Every setting word gives the same five flag probabilities.
The encoding preserves inner products. The inverse reads
only the initialized branch, with no dimension assumption.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (z w : Policy d)
variable (p : Choice d) (l : Flags)

theorem one_flag : dot (row (encode A B z) p l) (row (encode A B w) p l) =
    if valid l then conj (z p) * w p / 5 else 0 := by
  rw [solution,solution,Selection.dot_scale_l,Selection.dot_scale_r,dot_self,answer_mass]
  split
  · rw [map_mul,Complex.ofReal_one,mul_one]
    have h : conj (amp 5)*amp 5 = 1/5 := by rw [amp_real,amp_norm];norm_num
    linear_combination (norm := ring) conj (z p) * w p * h
  rw [Complex.ofReal_zero,mul_zero,mul_zero]

theorem split_dot (u v : Space d X → ℂ) :
    dot u v = ∑ p, ∑ l, dot (row u p l) (row v p l) := by
  rw [dot,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem encode_dot : dot (encode A B z) (encode A B w) = dot z w := by
  rw [split_dot]
  refine sum_congr rfl fun q _ => ?_
  rw [flags_sum]
  simp [one_flag,valid,start,onlyA,onlyB,both,stored]
  ring

theorem encode_weight : weight (encode A B z) = weight z := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,encode_dot]

theorem encode_add : encode A B (z+w) = encode A B z + encode A B w := by
  funext i
  simp only [encode,Pi.add_apply,mul_add,add_mul]

theorem encode_smul (a : ℂ) : encode A B (a • z) = a • encode A B z := by
  funext i
  simp only [encode,Pi.smul_apply,smul_eq_mul];ring

theorem recover_policy : coefficients A B (encode A B z) = z := by
  funext q
  have t : weight (initialState A B) = 1 := signal_unit ..
  have b : answer A B q start = initialState A B := by simp [answer,valid,lag,record,start,initialState]
  rw [coefficients,solution,b,Selection.dot_scale_r,dot_self,t,Complex.ofReal_one,mul_one,
    mul_div_cancel_left₀ _ amp_ne]

theorem distinct : Function.Injective (encode A B) :=
  Function.LeftInverse.injective (g:=coefficients A B) (recover_policy A B)

end ClockNetwork.Offset
