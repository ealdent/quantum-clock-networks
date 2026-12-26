import Formal.ClockWitnessCenter

/-!
Cancel a centered error by a Hermitian interaction acting only
on the span of the target and its residual. A bound on every
input, tight on the target, fixes its exact operator norm.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X]

open Selection
open scoped ComplexConjugate
variable (u v : X → ℂ)

def link : Operator X where
  toFun x := dot v x • u
  map_add' x y := by rw [dot_add_r,add_smul]
  map_smul' c x := by rw [dot_scale_r,mul_smul];rfl

theorem link_dot (x y : X → ℂ) : dot x (link u v y) = dot (link v u x) y := by
  change dot x (dot v y • u) = dot (dot u x • v) y
  rw [dot_scale_r,dot_scale_l,dual,mul_comm]

def cancel : Operator X := -(link u v + link v u)

theorem symmetric : SymmetricOp (cancel u v) := by
  intro x y
  have h (a b : X → ℂ) : dot a (cancel u v b) =
      -(dot a (link u v b)+dot a (link v u b)) := by
    rw [cancel,LinearMap.neg_apply,LinearMap.add_apply,← zero_sub (link u v b + _),
      dot_sub_r,dot_add_r]
    simp [dot]
  rw [← dual y (cancel _ _ _),h,h,map_neg,map_add,dual,dual,link_dot,link_dot v u x,
    add_comm (dot (link v u x) y)]

theorem link_apply (x : X → ℂ) : link u v x = dot v x • u := rfl

variable (q : weight u = 1) (o : dot u v = 0)
include q o
theorem hits : cancel u v u = -v := by
  rw [cancel,LinearMap.neg_apply,LinearMap.add_apply,link_apply,link_apply,← dual u v,
    o,map_zero,zero_smul,zero_add,dot_self,q,Complex.ofReal_one,one_smul]

theorem pair_mass (a b : ℂ) :
    weight (a • u + b • v) = Complex.normSq a + Complex.normSq b * weight v := by
  apply Complex.ofReal_injective
  have k (x y z : X → ℂ) : dot (x+y) z = dot x z + dot y z := by
    rw [← dual,dot_add_r,map_add,dual,dual]
  rw [← dot_self,k,dot_add_r,dot_add_r,Complex.ofReal_add,Complex.ofReal_mul]
  have n : dot v u = 0 := by rw [← dual,o,map_zero]
  simp only [dot_scale_l,dot_scale_r]
  simp [dot_self,n,o,q,Complex.normSq_eq_conj_mul_self,mul_assoc]
  ring

theorem bounded (x : X → ℂ) : weight (cancel u v x) ≤ weight v * weight x := by
  have k := Readout.cauchy v (removed u x)
  have y : dot v (removed u x) = dot v x := by
    rw [removed,dot_sub_r,dot_scale_r,← dual u v,o,map_zero,mul_zero,sub_zero]
  rw [y,removed_mass _ _ q] at k
  rw [cancel,LinearMap.neg_apply,LinearMap.add_apply,link_apply,link_apply]
  have n (z : X → ℂ) : weight (-z) = weight z := by simp [weight]
  rw [n,pair_mass u v q o]
  linarith only [k]

end ClockNetwork.Witness
