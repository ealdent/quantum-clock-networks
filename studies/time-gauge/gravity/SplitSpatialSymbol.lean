import SplitSpatialExpansion
import SplitWick

/-! # Cancellation of the two-creation and two-annihilation terms for translations -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open MvPolynomial (X pderiv coeff)
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def transfer (a b : Mode) : Op Frequency Slot :=
  LinearMap.mul ℂ States (X a) * (pderiv b).toLinearMap

theorem transfer_apply (a b : Mode) (v : States) :
    transfer a b v = X a * pderiv b v := rfl

theorem transfer_symbol (a b : Mode) :
    HasSymbol (transfer a b) (X (Sum.inl a) * X (Sum.inr b)) := by
  intro n m
  have hn : n - Finsupp.single a 1 ∈ (below_finite n).toFinset :=
    (below_finite n).mem_toFinset.mpr (show n - Finsupp.single a 1 ≤ n from tsub_le_self)
  have he : gram (number n) (transfer a b (number m)) =
      read n m ((X (Sum.inl a) * X (Sum.inr b)) * kernel (below_finite n).toFinset) := by
    rw [mul_assoc,read_left,read_right,read_kernel _ _ _ hn,transfer_apply,←gram_lower,
      partial_number,partial_number,gram_smul_left,gram_smul_right,map_natCast]
  rw [basis,basis,gram_smul_left,map_inv₀,Complex.conj_ofReal,map_smul,gram_smul_right,he,Grid.read]
  have hz (r : Occupation) : (Real.sqrt (weight r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos r)).ne'
  have hw (r : Occupation) : (Real.sqrt (weight r) : ℂ)^2 = (weight r : ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (weight_pos r).le]
  rw [←hw n,←hw m]
  field_simp [hz]

def productSymbol (a b : Mode) : BiPoly Mode :=
  symbol Cube.scale (a.1,a.2,true) * symbol Cube.scale (b.1,b.2,false)

def correction (a b : Mode) : BiPoly Mode :=
  productSymbol a b - Complex.I • (X (Sum.inl a) * X (Sum.inr b))

theorem correction_symmetric (a b : Mode) : correction a b = correction b a := by
  have hs : 2 * (MvPolynomial.C (Cube.scale:ℂ) : BiPoly Mode)^2 = 1 := by
    rw [←map_pow,←Complex.ofReal_pow,Cube.scale_sq]
    push_cast
    rw [←map_ofNat (MvPolynomial.C (σ:=Mode ⊕ Mode) (R:=ℂ)) 2,←map_mul]
    norm_num
  simp only [correction,productSymbol,symbol,mode,raiseCoeff,lowerCoeff,Bool.false_eq_true,
    if_false,if_true,MvPolynomial.smul_eq_C_mul,map_neg,map_mul]
  linear_combination
    (MvPolynomial.C Complex.I * (X (Sum.inl a) * X (Sum.inr b) -
      X (Sum.inl b) * X (Sum.inr a))) * hs

variable {Y : Vec R}

theorem Translation.cancels (h : Translation Y) (T : Finset Frequency) :
    (∑ a : Idx T, ∑ b : Idx T, (transport Y (globalMode a) (globalMode b) : ℂ) •
      correction (globalMode a) (globalMode b)) = 0 := by
  let g (a b : Idx T) : BiPoly Mode := (transport Y (globalMode a) (globalMode b) : ℂ) •
      correction (globalMode a) (globalMode b)
  have he : (∑ a, ∑ b, g a b) = -(∑ a, ∑ b, g a b) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [g]
    rw [h.skew (globalMode a) (globalMode b),Complex.ofReal_neg,neg_smul,correction_symmetric]
  exact CharZero.eq_neg_self_iff.mp he

theorem Translation.substitute (h : Translation Y) (T : Finset Frequency) :
    substitute Cube.scale T (polynomial Y T) =
      ∑ a : Idx T, ∑ b : Idx T, (transport Y (globalMode a) (globalMode b) : ℂ) •
        Complex.I • (X (Sum.inl (globalMode a)) * X (Sum.inr (globalMode b))) := by
  have he := h.cancels T
  simp only [correction,smul_sub,Finset.sum_sub_distrib] at he
  rw [polynomial,Wave.substitute]
  simp only [map_sum,map_smul,map_mul,MvPolynomial.aeval_X]
  exact sub_eq_zero.mp he

#print axioms transfer_apply
#print axioms transfer_symbol
#print axioms correction_symmetric
#print axioms Translation.cancels
#print axioms Translation.substitute
end ADM.SplitWick.Domain.Spatial
