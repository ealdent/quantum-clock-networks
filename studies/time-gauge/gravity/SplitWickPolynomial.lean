import SplitWickGrid
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Grid quadratures on the common polynomial domain

Each mode has a creation variable and its partial derivative. Even for
a finite grid this is an infinite-dimensional domain if any mode exists.
-/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial
set_option maxHeartbeats 600000

section Partial
variable {σ : Type}

private theorem second_variable (i j k : σ) :
    pderiv i (pderiv j (X k : MvPolynomial σ ℂ)) = 0 := by
  by_cases h : k = j
  · rw [h,pderiv_X_self,pderiv_one]
  rw [pderiv_X_of_ne h,map_zero]

theorem partial_comm (i j : σ) (f : MvPolynomial σ ℂ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [pderiv_C,pderiv_C,map_zero,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f k ih =>
    simp only [pderiv_mul,map_add,second_variable,ih,mul_zero,add_zero]
    abel

end Partial

abbrev Poly (α κ : Type) := MvPolynomial (α × κ) ℂ
abbrev Op (α κ : Type) := Module.End ℂ (Poly α κ)

variable {α κ : Type} (s : ℝ)

def field (a : Label α κ) : Op α κ where
  toFun f := lowerCoeff s a • pderiv (mode a) f + raiseCoeff s a • (X (mode a) * f)
  map_add' f g := by rw [map_add,mul_add,smul_add,smul_add]; abel
  map_smul' c f := by
    rw [Derivation.map_smul,mul_smul_comm,RingHom.id_apply,smul_add]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)

theorem field_apply (a : Label α κ) (f : Poly α κ) :
    field s a f = lowerCoeff s a • pderiv (mode a) f + raiseCoeff s a • (X (mode a) * f) :=
  rfl

variable [DecidableEq α] [DecidableEq κ]

private theorem ordered (a b : Label α κ) (f : Poly α κ) :
    field s a (field s b f) =
      (lowerCoeff s a * lowerCoeff s b) • pderiv (mode a) (pderiv (mode b) f) +
      C s a b • f +
      (lowerCoeff s a * raiseCoeff s b) • (X (mode b) * pderiv (mode a) f) +
      (raiseCoeff s a * lowerCoeff s b) • (X (mode a) * pderiv (mode b) f) +
      (raiseCoeff s a * raiseCoeff s b) • (X (mode a) * (X (mode b) * f)) := by
  simp only [field_apply,map_add,Derivation.map_smul,pderiv_mul,mul_smul_comm]
  rw [C_factor]
  by_cases h : mode a = mode b
  · rw [if_pos h,h,pderiv_X_self,one_mul]
    module
  rw [if_neg h,pderiv_X_of_ne (Ne.symm h),zero_mul]
  module

theorem ccr (a b : Label α κ) :
    field s a * field s b - field s b * field s a =
      (C s a b - C s b a) • (1 : Op α κ) := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    LinearMap.smul_apply,Module.End.one_apply,ordered,ordered,
    partial_comm (mode a) (mode b),mul_left_comm (X (mode a)) (X (mode b)) f]
  module

def family (α κ : Type) [DecidableEq α] [DecidableEq κ] (s : ℝ) :
    Family (Label α κ) (Op α κ) where
  φ := field s
  C := C s
  ccr := ccr s

@[simp] theorem family_C (a b : Label α κ) : (family α κ s).C a b = C s a b := rfl
@[simp] theorem family_φ (a : Label α κ) : (family α κ s).φ a = field s a := rfl

theorem canonical (x : α) (i : κ) :
    field s (x,i,false) * field s (x,i,true) - field s (x,i,true) * field s (x,i,false) =
      (Complex.I * (2*(s:ℂ)^2)) • (1 : Op α κ) := by
  rw [ccr,C_qp]

#print axioms partial_comm
#print axioms field_apply
#print axioms ccr
#print axioms family_C
#print axioms family_φ
#print axioms canonical
end ADM.SplitWick.Grid
