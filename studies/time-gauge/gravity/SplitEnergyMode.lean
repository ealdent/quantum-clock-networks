import SplitEnergyNumber
import SplitWickLimitCube
import SplitWickLimitVacuum

/-! # Number as the sum of two normally ordered mode squares -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave MvPolynomial
set_option maxHeartbeats 750000
variable {β κ : Type}

def square (a : Label β κ) : Op β κ := prepend Cube.scale a (prepend Cube.scale a 1)
def oscillator (k : β) (i : κ) : Op β κ :=
  (1/2 : ℂ) • (square (k,i,false) + square (k,i,true))

private theorem combine (r : ℂ) (u v w : Poly β κ) :
    (1/2 : ℂ) • ((r • (r • u + r • v) + r • (r • v + r • w)) +
      ((Complex.I*r) • ((Complex.I*r) • u + (-(Complex.I*r)) • v) +
       (-(Complex.I*r)) • ((Complex.I*r) • v + (-(Complex.I*r)) • w))) =
      (2*r^2) • v := by
  simp only [smul_add,smul_smul,neg_mul,mul_neg,neg_neg,mul_mul_mul_comm Complex.I r Complex.I,
    Complex.I_mul_I]
  module

theorem oscillator_apply (k : β) (i : κ) (y : Poly β κ) :
    oscillator k i y = X (k,i) * pderiv (k,i) y := by
  simp only [oscillator,square,LinearMap.smul_apply,LinearMap.add_apply,prepend_apply,
    Module.End.one_apply,mode,raiseCoeff,lowerCoeff,Bool.false_eq_true,if_false,if_true,
    mul_add,mul_smul_comm]
  rw [combine,←Complex.ofReal_pow,Cube.scale_sq]
  norm_num

theorem oscillator_coeff (k : β) (i : κ) (y : Poly β κ) (n : Occ β κ) :
    coeff n (oscillator k i y) = (n (k,i):ℂ) * coeff n y := by
  classical
  induction y using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial m a =>
    rw [oscillator_apply,pderiv_monomial,mul_comm,X,monomial_mul]
    by_cases hm : m (k,i) = 0
    · by_cases he : m = n
      · subst m
        simp [hm]
      simp [hm,he]
    rw [Finsupp.sub_add_single_one_cancel hm]
    by_cases he : m = n
    · subst m
      simp [mul_comm]
    simp [he]

theorem number_eq [Fintype κ] (T : Finset β) :
    (number T : Op β κ) = ∑ i : κ, ∑ k ∈ T, oscillator k i := by
  apply LinearMap.ext
  intro y
  apply MvPolynomial.ext
  intro n
  simp only [number,coeff_diagonal,count,Complex.ofReal_sum,Complex.ofReal_natCast,
    LinearMap.sum_apply,coeff_sum,oscillator_coeff,Finset.sum_mul]

#print axioms square
#print axioms oscillator
#print axioms oscillator_apply
#print axioms oscillator_coeff
#print axioms number_eq
end ADM.SplitWick.Energy
