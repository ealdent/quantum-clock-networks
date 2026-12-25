import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- An existence witness for the two-record score. The marker
   contributes 13, and the memory contributes 3 to the tension. -/
noncomputable section
namespace TwoReports
open Complex Set

def G (y : ℝ) :=
  (y+13)*((y+13)^2+2-9*y^2)-3*Real.sqrt (3*y^2-1)*((y+13)^2-y^2)

theorem root : ∃ y ∈ Icc (2:ℝ) 3, G y = 0 := by
  have hc : Continuous G := by unfold G; fun_prop
  have a : G 3 ≤ 0 := by
    have h : 5 ≤ Real.sqrt 26 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 26),Real.sqrt_nonneg 26]
    norm_num [G]
    linarith
  have b : 0 ≤ G 2 := by
    have h : Real.sqrt 11 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    norm_num [G]
    linarith
  exact intermediate_value_Icc' (by norm_num : (2:ℝ) ≤ 3) hc.continuousOn ⟨a,b⟩

def F (y z : ℂ) := (y-1+z)*(y+z)*(y+1+z)
def q (y z : ℂ) := F y (-z) / F y z

theorem nonzero (y k : ℝ) (hy : 2 ≤ y) : F y (k*I) ≠ 0 := by
  unfold F
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;>
    have hr := congrArg Complex.re h <;> simp at hr <;> linarith

theorem expand (y d k : ℝ) (hk : k^2=3*y^2-1) :
    F d (k*I) = (d*(d^2+2-9*y^2):ℝ) + (3*k*(d^2-y^2):ℝ)*I := by
  apply Complex.ext
  · simp [F,pow_two,Complex.mul_re,Complex.mul_im]
    linear_combination -3*d*hk
  · simp [F,pow_two,Complex.mul_re,Complex.mul_im]
    linear_combination -k*hk

theorem joint : ∃ y k : ℝ, 2 ≤ y ∧ y ≤ 3 ∧ 0 < k ∧
    q y (k*I)=1 ∧ q (↑(y+13:ℝ)) (k*I)= -I := by
  obtain ⟨y,⟨hy,hy'⟩,hz⟩ := root
  let k := Real.sqrt (3*y^2-1)
  have h : 0 < 3*y^2-1 := by nlinarith
  have hk : k^2 = 3*y^2-1 := Real.sq_sqrt h.le
  have hn : (-k)^2 = 3*y^2-1 := by rw [neg_sq,hk]
  have z : y+13 ≥ 2 := by linarith
  have eq : (y+13)*((y+13)^2+2-9*y^2) = 3*k*((y+13)^2-y^2) :=
    sub_eq_zero.mp hz
  refine ⟨y,k,hy,hy',Real.sqrt_pos_of_pos h,?_,?_⟩
  · rw [q,div_eq_iff (nonzero y k hy),one_mul,← neg_mul,← Complex.ofReal_neg,
      expand y y (-k) hn,expand y y k hk]
    simp
  · rw [q,div_eq_iff (nonzero (y+13) k z),← neg_mul,← Complex.ofReal_neg,
      expand y (y+13) (-k) hn,expand y (y+13) k hk,eq]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring

#print axioms root
#print axioms nonzero
#print axioms expand
#print axioms joint
end TwoReports
