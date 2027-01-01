import TorusShearLiftInverse
import NormalSqueeze

/-! # Five shear momenta forced by the unmodified unit-lapse symbol

On the marked vacuum image they are commuting derivatives. Symmetry of even
one such uncorrected derivative makes the constant section null.
-/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open TorusModuli (basis)
open TorusAtlas (Atlas)
open scoped InnerProductSpace
namespace Slice

variable {s c : ℝ} {u : Atlas s c} {r : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem qq (u : Atlas s c) (r : ℝ) (i j : Fin 5) :
    move (positionOp u r i) (positionOp u r j) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext d
  rw [move_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,Submodule.coe_sub,Pi.sub_apply,
    position_eval,position_eval,position_eval,position_eval,mul_left_comm,sub_self,smul_zero]
  rfl

private theorem pp_wave (r : ℝ) (i j : Fin 5) (V : Interaction) (Λ : ℝ) :
    move (shapeP (normalOp V Λ) detOp positions r i)
      (shapeP (normalOp V Λ) detOp positions r j) = 0 := by
  have e (a : Fin 5) : build (normalOp V Λ) detOp positions (basis a) =
      momentum V Λ (basis a) :=
    (actual_build V Λ (basis_sym a)).trans (momentum_eq V Λ (basis_sym a)).symm
  rw [shapeP,shapeP,smul_move,move_smul,e,e,momentum_commute V Λ (basis_sym i) (basis_sym j),
    smul_zero,smul_zero]

theorem pp (u : Atlas s c) (r : ℝ) (i j : Fin 5) (V : Interaction) (Λ : ℝ) :
    move (momentumOp u r i V Λ) (momentumOp u r j V Λ) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨ψ,eq⟩ := x.property.1
  apply Subtype.ext
  rw [momentumOp,momentumOp,down_move _ _ eq,pp_wave,LinearMap.zero_apply,map_zero]
  rfl

theorem momentum_one (u : Atlas s c) (r : ℝ) (i : Fin 5) (V : Interaction) (Λ : ℝ) :
    momentumOp u r i V Λ (one u r) = 0 := by
  apply Subtype.ext
  funext d
  have e := momentum_deriv i V Λ (one u r) (ψ:=seed) rfl d
  simp only [seed_apply] at e
  exact mul_left_cancel₀ Complex.I_ne_zero
    ((e.unique (hasDerivAt_const _ _)).trans (mul_zero _).symm)

/-- No symmetry assumption on the position is needed in the undrifted case.
The proof uses just the constant and its first position excitation. -/
theorem symmetric_null (i : Fin 5) (V : Interaction) (Λ : ℝ)
    {J₀ : Space u r →ₗ[ℂ] E} (hp : NormalField.Sym J₀ (momentumOp u r i V Λ)) :
    J₀ (one u r) = 0 := by
  have e := congrArg (fun y => ⟪J₀ (one u r),J₀ y⟫_ℂ)
    (LinearMap.congr_fun (ccr u r i i V Λ) (one u r))
  dsimp only at e
  rw [move_apply,momentum_one,map_zero,sub_zero,map_smul,inner_smul_right,← hp,
    momentum_one,map_zero,inner_zero_left,mul_zero,if_pos rfl,Module.End.one_apply] at e
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp e.symm

/-- A commuting correction can change this conclusion. If the corrected
operator and position are symmetric, the correction has a strictly positive
minimum size on a normalized constant with the stated position bound. -/
theorem drift_bound (i : Fin 5) (V : Interaction) (Λ : ℝ) {J₀ : Space u r →ₗ[ℂ] E}
    (T : Op (Space u r)) (hc : move T (positionOp u r i) = 0)
    (hp : NormalField.Sym J₀ (momentumOp u r i V Λ + T))
    (hq : NormalField.Sym J₀ (positionOp u r i))
    (ho : ‖J₀ (one u r)‖ = 1) (hb : ‖J₀ (positionOp u r i (one u r))‖ ≤ u.t) :
    1 ≤ 2 * ‖J₀ (T (one u r))‖ * u.t := by
  have h := weak_ccr hp hq ho (a:=1) (by
    rw [add_move,ccr,hc,add_zero,if_pos rfl,Complex.ofReal_one,one_smul])
  rw [abs_one,LinearMap.add_apply,momentum_one,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

#print axioms qq
#print axioms pp
#print axioms momentum_one
#print axioms symmetric_null
#print axioms drift_bound
end Slice

end ADM.Quantum.ShearLift
