import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Compression to the two-level memory, with arbitrary extra sectors
   that may be reached by a sharp readout. -/
noncomputable section
open Real
namespace Transverse

theorem compression {R : Type*} [Ring R] (p z : R) (h : p*p=p) :
    p*z*z*p = (p*z*p)*(p*z*p) + p*z*(1-p)*z*p := by
  have e : (p*z*p)*(p*z*p) = (p*z)*(p*p)*(z*p) := by noncomm_ring
  rw [e,h]
  noncomm_ring

theorem rotated (c s b d : ℝ) :
    ((c*b-s*d)^2 + (s*b+c*d)^2)/4 = (b^2+d^2)*((c^2+s^2)/4) := by ring

theorem pauli {R : Type*} [Ring R] (p q : R) (anti : p*q+q*p=0) :
    (p+q)*(p+q)=p*p+q*q := by
  calc
    _ = p*p+q*q+(p*q+q*p) := by noncomm_ring
    _ = _ := by rw [anti,add_zero]

theorem projectionScore (x y b d : ℝ) :
    ((3/40)*(b*(cos x-cos y)+d*(sin x-sin y)))^2 ≤ (3/20)^2*(b^2+d^2) := by
  have h : (cos x-cos y)^2 + (sin x-sin y)^2 ≤ 4 := by
    have a := cos_sub x y
    nlinarith only [neg_one_le_cos (x-y), a, sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]
  have t := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg b) (sq_nonneg d))
  nlinarith only [t, sq_nonneg (b*(sin x-sin y)-d*(cos x-cos y))]

theorem tradeoff (b d adv base change : ℝ) (hb : 0.024 < base)
    (score : adv^2 ≤ (3/20)^2*(b^2+d^2))
    (physical : (b^2+d^2)*base ≤ change) :
    (16/15)*adv^2 ≤ change ∧ (adv ≠ 0 → (16/15)*adv^2 < change) := by
  have h0 : 0 ≤ b^2+d^2 := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb.le h0]
  · intro h
    have hp : 0 < b^2+d^2 := by linarith [sq_pos_of_ne_zero h]
    linarith [mul_lt_mul_of_pos_left hb hp]

theorem alignment (base change : ℝ) (hb : 0.024 < base)
    (physical : (2/π)^2*base ≤ change) : 0.0097 < change := by
  have h : 0.636 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d20]
  have h' : (0.636:ℝ)^2 ≤ (2/π)^2 := by nlinarith
  linarith [mul_le_mul h' hb.le (by norm_num) (sq_nonneg _)]

#print axioms compression
#print axioms rotated
#print axioms pauli
#print axioms projectionScore
#print axioms tradeoff
#print axioms alignment
end Transverse
