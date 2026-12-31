import SplitWickLimitRead

/-! # Vacuum and adjoints of the sampled fields -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial
open scoped ComplexConjugate
variable {α β κ : Type}
set_option maxHeartbeats 650000

theorem prepend_apply (s : ℝ) (a : Label β κ) (U : Op β κ) (f : Poly β κ) :
    prepend s a U f = raiseCoeff s a • (X (mode a) * U f) +
      lowerCoeff s a • U (pderiv (mode a) f) := by
  rw [prepend,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    raise_apply,lower_apply,map_smul]

theorem prepend_symmetric (s : ℝ) (a : Label β κ) (U : Op β κ)
    (h : ∀ f g, gram (U f) g = gram f (U g)) (f g : Poly β κ) :
    gram (prepend s a U f) g = gram f (prepend s a U g) := by
  rw [prepend_apply,prepend_apply,gram_add_left,gram_add_right,gram_smul_left,gram_smul_left,
    gram_smul_right,gram_smul_right,lower_conj,raise_conj,gram_raise,h,h,gram_lower,add_comm]

theorem prepend_vacuum (s : ℝ) (a : Label β κ) (U : Op β κ) :
    gram 1 (prepend s a U 1) = 0 := by
  rw [prepend_apply,pderiv_one,map_zero,smul_zero,add_zero,gram_smul_right,
    ←gram_lower,pderiv_one]
  simp [gram]

namespace Frame
variable [DecidableEq α] [DecidableEq β] [DecidableEq κ] (F : Frame α β)

theorem wick_symmetric (l : List (Label α κ)) (f g : Poly β κ) :
    gram ((F.family κ).W l f) g = gram f ((F.family κ).W l g) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [F.normal,←gram_symm,gram_sum,gram_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,Complex.conj_ofReal,gram_symm,prepend_symmetric _ _ _ ih]

theorem vacuum (a : Label α κ) (l : List (Label α κ)) :
    gram 1 ((F.family κ).W (a::l) 1) = 0 := by
  rw [F.normal,gram_sum]
  simp only [prepend_vacuum,mul_zero,Finset.sum_const_zero]

theorem two_point (a b : Label α κ) :
    gram 1 ((F.family κ).φ a ((F.family κ).φ b 1)) = C F.t a b := by
  have h : (F.family κ).φ a * (F.family κ).φ b =
      (F.family κ).W [a,b] + C F.t a b • (1:Op β κ) := by
    rw [Family.W_two,Frame.family_C,sub_add_cancel]
  rw [←Module.End.mul_apply,h,LinearMap.add_apply,gram_add_right,F.vacuum,
    zero_add,LinearMap.smul_apply,Module.End.one_apply,gram_smul_right,gram_unit,coeff_zero_one,mul_one]

#print axioms wick_symmetric
#print axioms vacuum
#print axioms two_point
end Frame
#print axioms prepend_apply
#print axioms prepend_symmetric
#print axioms prepend_vacuum
end ADM.SplitWick.Wave
