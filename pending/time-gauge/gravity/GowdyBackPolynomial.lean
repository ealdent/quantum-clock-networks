import GowdyBackGauge
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # A common invariant algebraic domain for the canonical commutators

The representation on complex polynomials models position by multiplication
and momentum by minus i times partial differentiation. There is no norm
or assertion of square integrability of a bare polynomial.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
open MvPolynomial
variable {ι : Type*}

abbrev Domain (ι : Type*) := MvPolynomial ι ℂ
abbrev Op (ι : Type*) := Module.End ℂ (Domain ι)

def q (i : ι) : Op ι := LinearMap.mul ℂ (Domain ι) (X i)
def d (i : ι) : Op ι := (pderiv i).toLinearMap
def p (i : ι) : Op ι := (-Complex.I) • d i

theorem q_apply (i : ι) (a : Domain ι) : q i a = X i * a := rfl

theorem d_apply (i : ι) (a : Domain ι) : d i a = pderiv i a := rfl

theorem p_apply (i : ι) (a : Domain ι) : p i a = (-Complex.I) • pderiv i a := rfl

private theorem d2_X (i j k : ι) : pderiv i (pderiv j (X k : Domain ι)) = 0 := by
  by_cases e : k = j
  · rw [e,pderiv_X_self,pderiv_one]
  · rw [pderiv_X_of_ne e,map_zero]

theorem derivatives_commute (i j : ι) (a : Domain ι) :
    pderiv i (pderiv j a) = pderiv j (pderiv i a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp only [pderiv_C,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a k ha =>
    simp only [pderiv_mul,map_add,d2_X,ha]
    ring

theorem weyl : Weyl (@q ι) d where
  qq i j := by
    apply LinearMap.ext
    intro a
    simp only [ad_def,LinearMap.sub_apply,Module.End.mul_apply,q_apply,LinearMap.zero_apply]
    ring
  dd i j := by
    apply LinearMap.ext
    intro a
    simp only [ad_def,LinearMap.sub_apply,Module.End.mul_apply,d_apply,
      derivatives_commute i j,sub_self,LinearMap.zero_apply]
  dq i := by
    apply LinearMap.ext
    intro a
    simp only [ad_def,LinearMap.sub_apply,Module.End.mul_apply,q_apply,d_apply,
      pderiv_mul,pderiv_X_self,one_mul,add_sub_cancel_right,Module.End.one_apply]
  off i j hij := by
    apply LinearMap.ext
    intro a
    simp only [ad_def,LinearMap.sub_apply,Module.End.mul_apply,q_apply,d_apply,
      pderiv_mul,pderiv_X_of_ne hij.symm,zero_mul,zero_add,sub_self,LinearMap.zero_apply]

theorem ad_csmul (a b : Op ι) (c : ℂ) : ad a (c • b) = c • ad a b := by
  rw [ad_def,ad_def,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem ccr [DecidableEq ι] (i j : ι) :
    ad (q i) (p j) = if i = j then Complex.I • (1 : Op ι) else 0 := by
  rw [p,ad_csmul,ad_swap]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,weyl.dq]
    module
  · rw [if_neg e,weyl.off _ _ (Ne.symm e),neg_zero,smul_zero]

theorem pp (i j : ι) : ad (p i) (p j) = 0 := by
  rw [p,p,ad_csmul,ad_swap,ad_csmul,weyl.dd,smul_zero,neg_zero,smul_zero]

#print axioms derivatives_commute
#print axioms weyl
#print axioms ccr
#print axioms pp
end Polynomial
end ADM.Gowdy.Back
