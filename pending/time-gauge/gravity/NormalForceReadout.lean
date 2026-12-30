import NormalGenerate
import NormalPure

/-! # Testing the recovered observable with a half-density coordinate -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The last two rules are conditional on actual readings. In particular
these data alone do not supply an operator for the gradient. -/
structure VolumeReadout (ρ : Positions D) (K : Op D) (Y : R → Op D) : Prop where
  positions : ∀ f, ρ.acts (ofLabel (smearedHalf f)) (Y f)
  paired : ∀ f n, ρ.differentiates K (Y f) (smearedHalf f) (ofLabel (smearedHalf (mode n)))
  response : ∀ n, ρ.differentiates K (Y (mode n)) (smearedHalf (mode n))
    (ofLabel (gradientTest halfDensity))

theorem energy_push (n : ℕ) :
    push (smearedHalf (mode n)) (ofLabel (gradientTest halfDensity)) =
      (-3/16 * (n:ℝ)^2) • ofLabel (smearedHalf (mode n)) := by
  rw [push_label]
  apply Subtype.ext
  funext z
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ofLabel_eval,ofLabel_eval,
    gamma_step]
  rw [← half_gradient n z,gamma_at]
  rfl

theorem half_push (f g : R) :
    push (smearedHalf f) (ofLabel (smearedHalf g)) =
    ((-3/32:ℝ)*avg (f*g)) • ofLabel 1 := by
  rw [push_label]
  apply Subtype.ext
  funext z
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ofLabel_eval,ofLabel_eval,half_flat]
  change _ = _ * avg (region.read z 1)
  rw [map_one,avg_one,mul_one]

theorem switch {F Q : Op D} (K : Op D) (h : move F Q = 0) :
    move (move K F) Q = move (move K Q) F := by
  rw [move_move,h,move_zero,zero_sub,move_swap F,neg_neg]

namespace VolumeReadout

variable {ρ : Positions D} {K F : Op D} {Y : R → Op D} (d : VolumeReadout ρ K Y)
include d

theorem heat (h : ρ.acts (ofLabel (gradientTest halfDensity)) F) (n : ℕ) :
    move ((((-8/3:ℝ):ℂ)) • move K F) (Y (mode n)) =
      (((n:ℝ)^2:ℝ):ℂ) • Y (mode n) := by
  rw [smul_move,switch K (ρ.commute h (d.positions _)),
    (d.response n).rate h (d.positions _) _ (energy_push n),smul_smul]
  push_cast
  congr 1
  ring

theorem momentum (f : R) (n : ℕ) :
    move ((((-32/3:ℝ):ℂ)) • move K (Y f)) (Y (mode n)) =
      (Shear.coef f n:ℂ) • (1 : Op D) := by
  rw [smul_move,(d.paired f n).rate (d.positions _) ρ.unit _ (half_push _ _),
    smul_smul,Shear.coef,mul_comm (mode n)]
  push_cast
  congr 1
  ring

end VolumeReadout
#print axioms energy_push
#print axioms half_push
#print axioms switch
#print axioms VolumeReadout.heat
#print axioms VolumeReadout.momentum
end ADM.Quantum.NormalField
