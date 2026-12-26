import ClockFlow.WordWrite

/-! Change the two terms while fixing the sum and the state. Every
permutation of the nonempty words has a concrete unitary realization. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexConjugate
variable {n : ℕ}

theorem word_ext {U V : Op (2^n)} (h : ∀ s : Register n, U *ᵥ word s = V *ᵥ word s) : U = V := by
  have e (v : Fin (2^n) → ℂ) : U *ᵥ v = V *ᵥ v := by
    have a (A : Op (2^n)) := congrArg (fun x => A *ᵥ x) (resolution v)
    have m := a U
    have l := a V
    simp only [mulVec_sum,mulVec_smul,h] at m l
    exact (smul_right_injective _ (pow_ne_zero n (by norm_num : (2:ℂ)≠0))) (m.symm.trans l)
  exact Matrix.ext_of_mulVec_single fun _ => e _

def rearrange (e : Equiv.Perm (Register n)) : Op (2^n) :=
  Matrix.of fun i j => ((2:ℂ)^n)⁻¹ * ∑ s, word (e s) i * conj (word s j)

variable (e : Equiv.Perm (Register n))

theorem realizes (s : Register n) : rearrange e *ᵥ word s = word (e s) := by
  funext i
  simp only [mulVec,dotProduct,rearrange,of_apply,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,word_dual,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [mul_comm (word _ _),inv_mul_cancel_left₀ (pow_ne_zero n (by norm_num : (2:ℂ)≠0))]

theorem adjoint : (rearrange e)ᴴ = rearrange e.symm := by
  apply Matrix.ext
  intro i j
  simp only [rearrange,conjTranspose_apply,of_apply,← starRingEnd_apply,map_mul,map_sum,
    map_inv₀,map_pow,map_ofNat,starRingEnd_self_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  simp [mul_comm]

theorem undo : rearrange e.symm * rearrange e = 1 := by
  apply word_ext
  intro s
  rw [← mulVec_mulVec,realizes,realizes,Equiv.symm_apply_apply,one_mulVec]

theorem redo : rearrange e * rearrange e.symm = 1 := undo e.symm

def changeTerms : StarAlgEquiv ℂ (Op (2^n)) (Op (2^n)) where
  toFun X := rearrange e * X * rearrange e.symm
  invFun Y := rearrange e.symm * Y * rearrange e
  left_inv X := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,undo,one_mul,Matrix.mul_assoc,undo,mul_one]
  right_inv Y := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,redo,one_mul,Matrix.mul_assoc,redo,mul_one]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rearrange e.symm) (rearrange e),undo,one_mul]
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_star' X := by simp only [star_eq_conjTranspose,conjTranspose_mul,adjoint,
    Equiv.symm_symm,Matrix.mul_assoc]
  map_smul' a X := by rw [Matrix.mul_smul,Matrix.smul_mul]

end ClockFlow.Rungs
