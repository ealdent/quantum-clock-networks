import ModularTime.LineRun

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Test
variable (U : H ≃ₗᵢ[ℝ] H) (u : Function.Involutive U) (P : Test H)

def change : Test H where
  op := U.toContinuousLinearEquiv.toContinuousLinearMap.comp (P.op.comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  twice x := by
    change U (P.op (U.symm (U (P.op (U.symm x))))) = U (P.op (U.symm x))
    rw [U.symm_apply_apply,P.twice]
  sym x y := by
    change ⟪U (P.op (U.symm x)),y⟫_ℝ = ⟪x,U (P.op (U.symm y))⟫_ℝ
    have a := U.inner_map_map (P.op (U.symm x)) (U.symm y)
    have b := U.inner_map_map (U.symm x) (P.op (U.symm y))
    rw [U.apply_symm_apply] at a b
    rw [a,b,P.sym]

include u
theorem flip (x y : H) : ⟪U x,y⟫_ℝ = ⟪x,U y⟫_ℝ := by
  rw [← U.inner_map_map x (U y),u y]

theorem toChange (x : H) : (change U P).op x = U (P.op (U x)) := by
  change U (P.op (U.symm x)) = _
  have e : U.symm x = U x := U.symm_apply_eq.mpr (u x).symm
  rw [e]

theorem twiceDiff (x y : H) : ⟪x-U x,y-U y⟫_ℝ = 2*⟪x-U x,y⟫_ℝ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_sub_left,U.inner_map_map,flip U u]
  ring

theorem alignment (y : H) :
    let B := change U P
    P.op y - B.op y =
      P.op ((y-B.op y)-U (y-B.op y)) - ((B.op y-U (B.op y)) - P.op (B.op y-U (B.op y))) := by
  dsimp only
  simp only [map_sub,toChange U u P,show ∀ x, U (U x)=x from u,P.twice]
  abel

theorem rotated {ε : ℝ} (y : H)
    (h : ‖(change U P).op y-U ((change U P).op y)‖ ≤ ε*‖(change U P).op y‖)
    (m : ‖(y-(change U P).op y)-U (y-(change U P).op y)‖ ≤ ε*‖y-(change U P).op y‖)
    (p : 0 ≤ ε) :
    ‖P.op y - (change U P).op y‖ ≤ ε*‖y‖ := by
  rw [alignment U u P y]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,P.cancels,mul_zero,sub_zero]
  have a := pow_le_pow_left₀ (norm_nonneg _) ((P.contracts _).trans m) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) ((P.short _).trans h) 2
  rw [mul_pow] at a b ⊢
  linarith only [a,b,congrArg (fun z => ε^2*z) ((change U P).energy y)]

end Test

end ModularTime.HiddenLine

