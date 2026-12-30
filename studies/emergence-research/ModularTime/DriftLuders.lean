import ModularTime.DriftOrthogonal

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap
open scoped InnerProductSpace
open ModularTime.HiddenLine
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Copy
variable {W : Copy V H} (orth : W.read = adjoint W.put)
include orth

theorem portion (Q : Test H) (y : V) :
    ‖Q.op (W.put y)‖^2 = ⟪y,W.C Q.op y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,Q.sym,Q.twice,dual orth,C,comp_apply,comp_apply]

theorem lost (Q : Test H) (y : V) :
    ‖W.put y-Q.op (W.put y)‖^2 = ‖y‖^2 - ⟪y,W.C Q.op y⟫_ℝ := by
  have h := Q.energy (W.put y)
  rw [portion orth,norm_put orth] at h
  linarith

theorem exact_error (Q : Test H) (P : Test V) (x : V) :
    ‖W.out Q.op P.op x‖^2 =
     ⟪x-P.op x,(W.C Q.op - P.op) (x-P.op x)⟫_ℝ -
     ⟪P.op x,(W.C Q.op - P.op) (P.op x)⟫_ℝ := by
  have z : W.out Q.op P.op x =
      Q.op (W.put (x-P.op x)) - (W.put (P.op x) - Q.op (W.put (P.op x))) := by
    simp only [out,sub_apply,comp_apply,map_sub]
    abel
  rw [z,norm_sub_sq_real,Q.cancels,mul_zero,sub_zero,portion orth,lost orth]
  rw [sub_apply,sub_apply,map_sub P.op,P.twice,sub_self,sub_zero,inner_sub_right,
      real_inner_self_eq_norm_sq]
  ring

theorem projection {Q : Test H} {P : Test V} {f : ℝ} (fit : ‖W.C Q.op - P.op‖ ≤ f) :
    W.Fit Q.op P.op (Real.sqrt f) f := by
  have hf := (norm_nonneg _).trans fit
  have z : ∀ y : V, |⟪y,(W.C Q.op-P.op) y⟫_ℝ| ≤ f*‖y‖^2 := by
    intro y
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := ((W.C Q.op-P.op).le_of_opNorm_le fit y)
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by ring_nf; exact le_rfl)
  have m : ‖W.out Q.op P.op‖ ≤ Real.sqrt f := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [exact_error orth,mul_pow,Real.sq_sqrt hf]
    linarith [(abs_le.mp (z (x-P.op x))).2,(abs_le.mp (z (P.op x))).1,
      congrArg (f*·) (P.energy x)]
  refine ⟨operator_bound P,operator_bound Q,m,?_,fit⟩
  rw [reverse orth,self,self]
  exact m

end Copy
end ModularTime.Drift

