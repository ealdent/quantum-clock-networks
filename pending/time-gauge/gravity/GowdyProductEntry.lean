import GowdyProductEntryBase

/-! # Adjoint, multiplication and exact norm of a local matrix unit -/
noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem linear_ext_ket {h : Vacuum H} {A B : Space h →L[ℂ] Space h}
    (hk : ∀ f : Word h, A (ket f) = B (ket f)) : A = B := by
  refine ContinuousLinearMap.ext fun x =>
    induction (P := fun y => A y = B y) x
      (isClosed_eq A.continuous B.continuous) hk (by simp) ?_ ?_
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro r x hx
    rw [map_smul,map_smul,hx]

theorem entry_adjoint (h : Vacuum H) (n : ℕ) (v w : H) :
    ContinuousLinearMap.adjoint (entry h n v w) = entry h n w v := by
  refine linear_ext_ket fun f => ext_ket fun g => ?_
  have h₁ := inner_fill g f n v (f.val n)
  rw [fill_self] at h₁
  rw [ContinuousLinearMap.adjoint_inner_right,entry_ket,entry_ket,inner_smul_left,
    inner_smul_right,inner_conj_symm,slot_apply,slot_apply,h₁,inner_fill_right g f n w]
  ring

theorem entry_inner (h : Vacuum H) (n : ℕ) (v w : H) (x y : Space h) :
    ⟪entry h n v w x,y⟫_ℂ = ⟪x,entry h n w v y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,entry_adjoint]

theorem entry_comp (h : Vacuum H) (n : ℕ) (v w u z : H) (x : Space h) :
    entry h n v w (entry h n u z x) = ⟪w,u⟫_ℂ • entry h n v z x := by
  have hm : (entry h n v w).comp (entry h n u z) = ⟪w,u⟫_ℂ • entry h n v z := by
    apply linear_ext_ket
    intro f
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,entry_ket,
      entry_ket,map_smul,entry_slot,smul_comm]
  exact DFunLike.congr_fun hm x

private theorem inner_self_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ‖⟪x,x⟫_ℂ‖ = ‖x‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

private theorem entry_square (h : Vacuum H) (n : ℕ) (v w : H) (x : Space h) :
    ‖entry h n v w x‖^2 ≤ ‖x‖ * (‖v‖^2 * ‖entry h n w w x‖) := by
  rw [← inner_self_norm,entry_inner,entry_comp]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_smul,inner_self_norm]

theorem entry_le (h : Vacuum H) (n : ℕ) (v w : H) (x : Space h) :
    ‖entry h n v w x‖ ≤ ‖v‖ * ‖w‖ * ‖x‖ := by
  have hw : ‖entry h n w w x‖ ≤ ‖w‖^2 * ‖x‖ := by
    rcases (norm_nonneg (entry h n w w x)).eq_or_lt with he | he
    · rw [← he]
      positivity
    apply le_of_mul_le_mul_right _ he
    rw [← pow_two]
    exact (entry_square h n w w x).trans_eq (by ring)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (entry_square h n v w x).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg ‖v‖))
    (norm_nonneg x)).trans_eq (by ring)

theorem entry_norm (h : Vacuum H) (n : ℕ) (v w : H) :
    ‖entry h n v w‖ = ‖v‖ * ‖w‖ := by
  refine le_antisymm ((entry h n v w).opNorm_le_bound (by positivity)
    (entry_le h n v w)) ?_
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · rw [← hw,mul_zero]
    exact norm_nonneg (entry h n v w)
  have hs (u : H) : ‖slot (reference h) n u‖ = ‖u‖ := by
    have hf : fill (reference h) n h.val = reference h := fill_self _ _
    rw [slot_apply,norm_fill,hf,reference_norm,one_mul]
  have he := (entry h n v w).le_opNorm (slot (reference h) n w)
  rw [entry_slot,norm_smul,inner_self_norm,hs,hs] at he
  apply le_of_mul_le_mul_right _ hw
  exact (show ‖v‖ * ‖w‖ * ‖w‖ = ‖w‖^2 * ‖v‖ by ring).le.trans he

#print axioms entry_adjoint
#print axioms entry_inner
#print axioms entry_comp
#print axioms entry_le
#print axioms entry_norm

end ADM.Gowdy.Product
