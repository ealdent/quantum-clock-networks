import Formal.ClockPointerEnergy

/-!
Relate the quadratic form to the action of an operator. The real
part of the inner product on the entire tensor product is invariant
under the two local pointer unitaries.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open Readout
open scoped ComplexConjugate
variable (w u v : Joint X)
def form := ∑ i, ∑ j, (dot (w i j) (u i j)).re

theorem self : form w w = total w := by
  simp only [form,total,dot_self,Complex.ofReal_re]

theorem reflected : form (reflect w) (reflect u) = form w u := sum_comm

theorem plus : form w (u+v) = form w u + form w v := by
  simp only [form,dot,Pi.add_apply,mul_add,sum_add_distrib,Complex.add_re]

theorem difference : total (u-w) = total u + total w - 2*form w u := by
  have k (i j) : weight (u i j-w i j) =
      weight (u i j)+weight (w i j)-2*(dot (w i j) (u i j)).re := by
    have a := Readout.difference (u i j) (w i j) 1
    simpa only [Pi.sub_def,map_one,one_mul] using a
  simp only [total,form,Pi.sub_apply,k,sum_sub_distrib,sum_add_distrib,mul_sum]

theorem dressed (M : Experiment X) : form (dress M w) (dress M u) = form w u := by
  have d : dress M (u-w) = dress M u - dress M w := by
    simpa only [one_smul,Pi.sub_def] using joint_linear u M w 1 1
  have t := difference (dress M w) (dress M u)
  rw [← d,unitary,unitary,unitary,difference] at t
  linarith

variable (L : Ket Label)
def pin (i j : Label) (x : X) := ∑ k, conj (L.amp k) * diff L w k i j x

theorem vanishes (h : field L w = 0) : pin w L = 0 := by
  have v := (field_zero ..).mp h
  funext i j x
  simp only [pin,diff,v _ _ _,sub_self,Pi.zero_apply,mul_zero,sum_const_zero]

omit [Fintype X] in
theorem cross (a b x y : ℂ) :
    (conj x * (conj b * (b*x-a*y))).re + (conj y * (conj a * (a*y-b*x))).re =
    Complex.normSq (b*x-a*y) := by
  have h : conj x * (conj b * (b*x-a*y)) + conj y * (conj a * (a*y-b*x)) =
      (b*x-a*y)*conj (b*x-a*y) := by rw [map_sub,map_mul,map_mul]; ring
  rw [← Complex.add_re,h,Complex.mul_conj,Complex.ofReal_re]

theorem expected : form w (pin w L) = field L w := by
  let s (i k : Label) := ∑ j, ∑ x, (conj (w i j x) * (conj (L.amp k) * diff L w k i j x)).re
  have h : form w (pin w L) = ∑ i, ∑ k, s i k := by
    simp only [form,pin,dot,mul_sum,Complex.re_sum,s]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have d (i k : Label) : s i k + s k i = ∑ j, weight (diff L w i k j) := by
    unfold s weight
    rw [add_comm,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => cross (L.amp k) (L.amp i) (w k j x) (w i j x)
  have k : (∑ i, ∑ k, s i k) = ∑ i, ∑ k, s k i := sum_comm
  rw [h,field,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [k]
  simp only [← sum_add_distrib,d]

end ClockNetwork.Notebook
