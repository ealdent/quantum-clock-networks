import AlgebraicForms

/-! # Even lapses strictly positive everywhere suffice -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ FieldTest
open scoped InnerProductSpace
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 205000

def Forward (N : R) := ∀ x, 0 < eval x N

theorem forward_pair (N : R) : Forward (N + (N^2+1)) ∧ Forward (N^2+1) := by
  constructor <;> intro x <;> simp only [map_add,map_pow,map_one]
  · nlinarith [sq_nonneg (eval x N + 1/2)]
  · positivity

variable (u : Interaction) (Λ : ℝ)

theorem forward_difference (N : R) :
    H u Λ N = H u Λ (N + (N^2+1)) - H u Λ (N^2+1) := by
  apply LinearMap.ext
  intro p
  rw [H_add,LinearMap.sub_apply,LinearMap.add_apply,add_sub_cancel_right]

theorem forward_dual {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (l : Wave →ₗ[ℂ] Y) (h : ∀ N, Forward N → ∀ p, l (H u Λ N p) = 0) : l = 0 := by
  apply no_dual l u Λ
  intro N p
  rw [forward_difference,LinearMap.sub_apply,map_sub,h _ (forward_pair N).1,
    h _ (forward_pair N).2,sub_zero]

theorem forward_null {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j : Wave →ₗ[ℂ] K) (h : ∀ N, Forward N → formSymmetric j (H u Λ N)) : j = 0 := by
  apply no_symmetric j u Λ
  intro N p q
  rw [forward_difference,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,
    inner_sub_left,inner_sub_right,h _ (forward_pair N).1,h _ (forward_pair N).2]

#print axioms forward_pair
#print axioms forward_difference
#print axioms forward_dual
#print axioms forward_null
end ADM.Quantum.Algebraic
