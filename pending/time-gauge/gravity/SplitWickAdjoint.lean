import SplitWickGram

/-! # Quadratures and real Wick words are symmetric on the polynomial domain -/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial
open scoped ComplexConjugate
set_option maxHeartbeats 600000

section
variable {σ : Type}

theorem coeff_partial (n : σ →₀ ℕ) (i : σ) (f : MvPolynomial σ ℂ) :
    coeff n (pderiv i f) = ((n i:ℂ)+1) * coeff (n + Finsupp.single i 1) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial m a =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases h : m = n + Finsupp.single i 1
    · subst m
      simp [add_tsub_cancel_right,mul_comm]
    rw [if_neg h,mul_zero]
    split
    · rename_i hs
      have hz : m i = 0 := by
        by_contra hn
        exact h (by rw [←hs,Finsupp.sub_add_single_one_cancel hn])
      rw [hz,Nat.cast_zero,mul_zero]
    rfl

theorem gram_raise (i : σ) (f g : MvPolynomial σ ℂ) :
    gram (X i * f) g = gram f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => rw [mul_add,gram_add_left,gram_add_left,hf,hh]
  | monomial n a =>
    rw [mul_comm,X,monomial_mul,mul_one,gram_monomial,gram_monomial,weight_succ,coeff_partial]
    push_cast
    ring

theorem gram_lower (i : σ) (f g : MvPolynomial σ ℂ) :
    gram (pderiv i f) g = gram f (X i * g) := by
  rw [←gram_symm f,gram_raise,gram_symm]

end

variable {α κ : Type} (s : ℝ)

theorem lower_conj (a : Label α κ) : conj (lowerCoeff s a) = raiseCoeff s a := by
  rcases a with ⟨x,i,_|_⟩ <;> simp [lowerCoeff,raiseCoeff]

theorem raise_conj (a : Label α κ) : conj (raiseCoeff s a) = lowerCoeff s a := by
  rw [←lower_conj,starRingEnd_self_apply]

theorem field_symmetric (a : Label α κ) (f g : Poly α κ) :
    gram (field s a f) g = gram f (field s a g) := by
  rw [field_apply,field_apply,gram_add_left,gram_add_right,
    gram_smul_left,gram_smul_left,gram_smul_right,gram_smul_right,
    lower_conj,raise_conj,gram_lower,gram_raise,add_comm]

variable [DecidableEq α] [DecidableEq κ]

/-- Every real-labelled Wick monomial is symmetric, including words in
noncommuting Q and P. This is symmetry on the algebraic domain only. -/
theorem wick_symmetric (l : List (Label α κ)) (f g : Poly α κ) :
    gram ((family α κ s).W l f) g = gram f ((family α κ s).W l g) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [apply_cons,apply_cons,gram_add_left,gram_add_right,
      gram_smul_left,gram_smul_left,gram_smul_right,gram_smul_right,
      lower_conj,raise_conj,gram_raise,ih,ih,gram_lower,add_comm]

theorem two_point (a b : Label α κ) :
    gram 1 (field s a (field s b 1)) = C s a b := by
  rw [←field_symmetric,field_apply,field_apply,pderiv_one,pderiv_one,
    smul_zero,smul_zero,zero_add,zero_add,mul_one,mul_one,gram_smul_left,
    gram_smul_right,raise_conj]
  have he : gram (X (mode a)) (X (mode b) : Poly α κ) =
      if mode a = mode b then 1 else 0 := by
    rw [←mul_one (X (mode a) : Poly α κ),gram_raise,gram_unit]
    by_cases h : mode a = mode b
    · rw [if_pos h,h,pderiv_X_self,coeff_zero_one]
    rw [if_neg h,pderiv_X_of_ne (Ne.symm h),coeff_zero]
  rw [he,C_factor]
  split <;> simp

#print axioms coeff_partial
#print axioms gram_raise
#print axioms gram_lower
#print axioms lower_conj
#print axioms raise_conj
#print axioms field_symmetric
#print axioms wick_symmetric
#print axioms two_point
end ADM.SplitWick.Grid
