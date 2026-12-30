import ModularTime.DriftReadout
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ModularTime.LineMotion

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap
open scoped InnerProductSpace
open ModularTime.HiddenLine
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Copy
variable {W : Copy V H} (orth : W.read = adjoint W.put)

omit [CompleteSpace V] in
theorem operator_bound (P : Test V) : ‖P.op‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using P.contracts x

theorem self (P : Test V) : adjoint P.op = P.op :=
  (eq_adjoint_iff P.op P.op).mpr P.sym |>.symm

include orth

theorem reverse {Q : H →L[ℝ] H} {P : V →L[ℝ] V} :
    ‖W.back Q P‖ = ‖W.out (adjoint Q) (adjoint P)‖ := by
  rw [← adjoint.norm_map (W.back Q P),back,map_sub,adjoint_comp,adjoint_comp,
    orth,adjoint_adjoint,out]

theorem reverseC {Q : H →L[ℝ] H} {P : V →L[ℝ] V} :
    ‖W.C (adjoint Q)-adjoint P‖ = ‖W.C Q-P‖ := by
  rw [← adjoint.norm_map (W.C Q-P),map_sub,C,C,orth,adjoint_comp,adjoint_comp,
    adjoint_adjoint,comp_assoc]

theorem dual (x : V) (y : H) :
    ⟪W.put x,y⟫_ℝ = ⟪x,W.read y⟫_ℝ := by rw [orth,adjoint_inner_right]

theorem same (x y : V) :
    ⟪W.put x,W.put y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [dual orth, ← comp_apply,W.isometry,one_def,id_apply]

theorem norm_put (x : V) : ‖W.put x‖ = ‖x‖ := by
  have h := same orth x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Copy
end ModularTime.Drift

