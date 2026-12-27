import Formal.ClockFiniteDialFrame

/-!
Each clock label is a positive rank-one effect, so completeness
gives the individual upper bound. The probability of any one label
on a marked input is at most one over the marker dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)

open scoped ComplexConjugate
open Selection Reservoir
namespace Rule

theorem positive_mean (k : A) (u : I → ℂ) :
    mean (R.read b k) u = R.prob k * Complex.normSq (dot (R.vector b k) u) := by
  rw [mean,read,LinearMap.smul_apply,outer_apply,dot_scale_r,dot_scale_r,← dual (R.vector b k) u,
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem measurement : POVM (R.read b) := by
  apply assembled
  · intro k u v
    rw [read,LinearMap.smul_apply,LinearMap.smul_apply,dot_scale_r,dot_scale_l,
      Complex.conj_ofReal,outer_sym]
  · intro k u
    rw [positive_mean]
    exact mul_nonneg (R.positive k).le (Complex.normSq_nonneg _)
  intro u v
  rw [← Monitor.matrix_sum,R.complete,Module.End.one_apply]

theorem size (k : A) : weight (R.vector b k) = Fintype.card I := by
  have h (i : I) : Complex.normSq (R.vector b k i) = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,vector,rotation_unit,Complex.ofReal_one]
  simp [weight,h]

theorem atom [Nonempty I] (k : A) : R.prob k * Fintype.card I ≤ 1 := by
  have e := ((R.measurement 0).1 k).upper (R.vector 0 k)
  rw [positive_mean,dot_self,size,Complex.normSq_ofReal,← mul_assoc] at e
  exact le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm) (by positivity)

include R in
theorem at_least [Nonempty I] : Fintype.card I ≤ Fintype.card A := by
  have e := sum_le_sum (s:=univ) (fun i _ => R.atom i)
  rw [← sum_mul,R.total,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact_mod_cast e

end Rule

end ClockNetwork.FiniteDial
