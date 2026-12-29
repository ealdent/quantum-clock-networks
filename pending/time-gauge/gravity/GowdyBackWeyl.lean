import GowdyBackCharge

/-! # Derivation of the residual infinitesimal translations from Weyl relations

Here d is i times the self-adjoint-convention momentum. The polynomial
model below verifies the relations with ordinary partial derivatives.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

def ad (R : A) : A →ₗ[ℝ] A where
  toFun a := R*a - a*R
  map_add' a b := by rw [mul_add,add_mul]; abel
  map_smul' c a := by simp only [mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem ad_def (R a : A) : ad R a = R*a - a*R := rfl

theorem ad_swap (R a : A) : ad R a = -ad a R := (neg_sub _ _).symm

theorem ad_mul (R a b : A) : ad R (a*b) = ad R a * b + a * ad R b := by
  simp only [ad_def,sub_mul,mul_sub,mul_assoc]
  abel

theorem ad_zero (R a : A) : ad R a = 0 ↔ R*a = a*R := sub_eq_zero

structure Weyl (q d : ι → A) : Prop where
  qq : ∀ i j, ad (q i) (q j) = 0
  dd : ∀ i j, ad (d i) (d j) = 0
  dq : ∀ i, ad (d i) (q i) = 1
  off : ∀ i j, i ≠ j → ad (d i) (q j) = 0

namespace Frame
variable (B : Frame ι) {q d : ι → A}

def Rotates (R : A) (a : ι → A) : Prop := ∀ i, ad R (a i) = B.rotate a i

omit [Fintype ι] in
theorem diagonal_commutes (h : Weyl q d) (i : ι) :
    d i * B.rotate q i = B.rotate q i * d i := by
  apply (ad_zero _ _).mp
  rw [rotate,map_smul]
  by_cases e : i = B.partner i
  · have hz := B.skew i
    rw [← e] at hz
    rw [← e, show B.weight i = 0 by linarith,zero_smul]
  · rw [h.off _ _ e,smul_zero]

theorem ordered (h : Weyl q d) :
    B.translation q d = ∑ i, B.rotate q i * d i := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => B.diagonal_commutes h i
  rw [translation,e]
  module

theorem rotates_q (h : Weyl q d) : B.Rotates (B.translation q d) q := by
  classical
  intro i
  rw [B.ordered h,ad_swap,map_sum,Finset.sum_eq_single i]
  · rw [ad_mul,rotate,map_smul,h.qq,smul_zero,zero_mul,zero_add,ad_swap,h.dq,
      mul_neg,mul_one,neg_neg]
  · intro j _ hji
    rw [ad_mul,rotate,map_smul,h.qq,smul_zero,zero_mul,zero_add,ad_swap,h.off _ _ hji,
      neg_zero,mul_zero]
  · simp

theorem rotates_d (h : Weyl q d) : B.Rotates (B.translation q d) d := by
  classical
  intro i
  rw [B.ordered h,B.by_parts,ad_swap,map_neg,neg_neg,map_sum,Finset.sum_eq_single i]
  · rw [ad_mul,rotate,map_smul,h.dd,smul_zero,mul_zero,add_zero,h.dq,one_mul]
  · intro j _ hji
    rw [ad_mul,rotate,map_smul,h.dd,smul_zero,mul_zero,add_zero,h.off _ _ hji.symm,zero_mul]
  · simp

#print axioms ordered
#print axioms rotates_q
#print axioms rotates_d
end Frame
end ADM.Gowdy.Back
