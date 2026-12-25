import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace Sealed

/-- Given a balanced state's raw readout in two opposite-X sectors,
    trine stationarity tested on a purification component with the unique
    positive sign forces the other nonzero components to be collinear. -/
theorem unique_side (b c r s : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hr : r ≤ 1) (hs : s ≤ 1) (bal : b+c=b*r+c*s) :
    r=1 ∧ (c=0 ∨ s=1) := by
  have h : 0 ≤ c*(1-s) := mul_nonneg hc (sub_nonneg.mpr hs)
  have q : b*(1-r)=0 := by
    nlinarith only [bal,h,mul_nonneg hb.le (sub_nonneg.mpr hr)]
  have k := (mul_eq_zero.mp q).resolve_left hb.ne'
  have l : c*(1-s)=0 := by linarith
  refine ⟨by linarith, ?_⟩
  rcases mul_eq_zero.mp l with hc'|hs'
  · exact Or.inl hc'
  · exact Or.inr (by linarith)

/-- Half-overlap at uniform weight 1/3 forces memory off-diagonal magnitude
    1/6 in the matched pair. -/
theorem magnitude (v : ℝ) (h : v^2=(1/3:ℝ)^2*(1/4)) :
    |v| = 1/6 := by
  nlinarith [sq_abs v,abs_nonneg v]

/-- Two distinct orthogonal memory rows cannot give an unpaired
    direction with nonzero imaginary quadrature. -/
theorem antipode (x y : ℝ) (u : x^2+y^2=1) (row : x^2=1) : y=0 := by
  nlinarith

/-- A nonuniform pole-plus-pair trine, read in its own register. -/
theorem trine (surv0 surv1 surv2 : ℝ)
    (pole : surv0=1) (pair : surv1=1/2 ∧ surv2=1/2) :
    1-(surv0+surv1+surv2)/3=1/3 := by
  obtain ⟨p,q⟩ := pair
  linarith

/-- Real pointer contributions for two orthogonal axes and their negatives.
    x,y need not be specified at the outset. -/
theorem square (x y : ℝ) (h : x^2+y^2=1) :
    1-((1+x^2)/2+(1+y^2)/2+(1+(-x)^2)/2+(1+(-y)^2)/2)/4=1/4 := by
  nlinarith

variable {I : Type} [Fintype I]
theorem repeatable (p x s : I → ℝ) (h : ∀ i, s i=(1+(x i)^2)/2)
    (hp : ∑ i, p i=1) :
    1-(∑ i, p i*s i)=(1-(∑ i, p i*(x i)^2))/2 := by
  have m : (∑ i, p i*s i) = ∑ i, (p i + p i*(x i)^2)/2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [h]; ring
  rw [m]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib,hp]
  ring

/-- Signal inferred on the surviving B,C block from two exterior
    states. a and c are the normalized amplitudes of A,C in the
    endpoint vector. The constant contamination is from the vacuum. -/
theorem overlap (a c x y z w : ℝ) :
    4*((a^2/2)^2+(1/2:ℝ)^2+(c^2/2)^2+
      2*((c*x/2)*(c*z/2)+(c*y/2)*(c*w/2))) -
      (a^4+1+c^4) = 2*c^2*(x*z+y*w) := by ring

#print axioms unique_side
#print axioms magnitude
#print axioms antipode
#print axioms trine
#print axioms square
#print axioms repeatable
#print axioms overlap
end Sealed
