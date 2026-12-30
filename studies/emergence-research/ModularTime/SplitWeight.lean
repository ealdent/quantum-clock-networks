import ModularTime.LegGraph
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Real

def weight (x : ℝ) := x - √x
def primitiveWeight (x : ℝ) := x^2*(1/2) - (2/3)*x*√x
def averaged (x : ℝ) :=
  (2 * weight x + 2 * ∫ y in (4:ℝ)..x, weight y) / (2+x)

theorem primitive {x : ℝ} (h : 0 < x) :
    HasDerivAt primitiveWeight (weight x) x := by
  have v := Real.hasDerivAt_sqrt h.ne'
  have i := hasDerivAt_id' x
  have p := Real.sqrt_pos.mpr h
  unfold primitiveWeight weight
  convert (((i.fun_pow 2).mul_const (1/2)).sub (((i.const_mul ((2:ℝ)/3))).mul v)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  nlinarith [Real.sq_sqrt h.le]

theorem splitIntegral {x : ℝ} (h : 4 ≤ x) :
    (∫ y in (4:ℝ)..x, weight y) = x^2/2 - (2/3)*x*√x - 8/3 := by
  have c : Continuous weight := by unfold weight;fun_prop
  have s : √(4:ℝ) = 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg 4]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitiveWeight)
    (fun t ht => primitive (by
      rw [uIcc_of_le h] at ht
      linarith [ht.1])) (c.intervalIntegrable _ _)]
  unfold primitiveWeight
  rw [s]
  ring

theorem difference {x : ℝ} (h : 4 ≤ x) :
    weight x - averaged x = (x*√x / 3 + 16/3) / (2+x) := by
  have a : 0 < 2+x := by linarith
  rw [averaged, splitIntegral h, weight]
  field_simp
  ring

theorem gain {x : ℝ} (h : 4 ≤ x) :
    √(2+x) ≤ 6 * (weight x - averaged x) := by
  have xp : 0 < x := by linarith
  have d : 0 < 2+x := by linarith
  have u : √(2+x) ≤ 4/3 * √x := by
    have l : (√(2+x))^2 ≤ (4/3 * √x)^2 := by
      rw [mul_pow,Real.sq_sqrt d.le,Real.sq_sqrt xp.le]
      linarith
    nlinarith [Real.sqrt_nonneg (2+x),Real.sqrt_nonneg x]
  rw [difference h,←mul_div_assoc,le_div_iff₀ d]
  have z : (2+x) * (4/3) ≤ 2*x := by linarith
  linarith [mul_le_mul_of_nonneg_right u d.le,
    mul_le_mul_of_nonneg_right z (Real.sqrt_nonneg x)]

theorem level {x : ℝ} (h : 4 ≤ x) :
    1 ≤ weight x ∧ weight x ≤ 2+x := by
  unfold weight
  have s := Real.sq_sqrt (show 0 ≤ x by linarith)
  constructor
  · nlinarith [sq_nonneg (√x-1)]
  · linarith [Real.sqrt_nonneg x]

end ModularTime.Comparison.Evolution
end
