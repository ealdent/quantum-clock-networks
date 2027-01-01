import EraseRecovery
import Mathlib.Tactic.Module

/-! # The single traced force of the ADM potential supplies the recovered mode

This calculation concerns integrated configuration functions. It does
not assume a Hilbert-space realization of the quantum normal.
-/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

/-- Euler variation plus 3/2 of a potential. The kinetic weight is -3/2. -/
def traceForce (x : Integrated) : Integrated := (1/2:ℝ) • unitAction x + (3/2:ℝ) • x

private theorem noGrad_scale (r : ℝ) {a : L} (ha : Conformal.NoGrad a) :
    Conformal.NoGrad (r • a) := by
  intro f
  rw [Derivation.map_smul,Derivation.map_smul,ha f,Algebra.smul_def,Algebra.smul_def]
  ring

private theorem force_split (e : L) :
    traceForce (ofLabel e) = ofLabel
      ((1/2:ℝ) • Conformal.Z 1 (e + Conformal.curvature)
       + (3/2:ℝ) • (e + Conformal.curvature) - 2 * Conformal.curvature) := by
  have d : (2:ℝ) • Conformal.curvature = 2 * Conformal.curvature := by
    rw [Algebra.smul_def,map_ofNat]
  rw [traceForce,unit_action,Conformal.integrated_sub,map_add,map_smul,map_smul,
    ← d,map_smul,← Conformal.action_label,← Conformal.action_label,
    map_add,map_add,Conformal.action_curvature,one_mul]
  module

theorem recover_energy (u : Interaction) (Λ : ℝ) :
    recoverGradient (traceForce (ofLabel (energyDensity u Λ))) =
      ofLabel (gradientTest halfDensity) := by
  have h := Conformal.noGrad_energy u Λ
  rw [force_split]
  exact recover_force ((noGrad_scale _ h.scale).add (noGrad_scale _ h))

theorem energy_response (u : Interaction) (Λ : ℝ) (n : ℕ) (z : Q) :
    (pairAt 1 (recoverGradient (traceForce (ofLabel (energyDensity u Λ))))
      (ofLabel (smearedHalf (mode n)))).val z =
      (-3/16 * (n:ℝ)^2) * region.calculus.value z (smearedHalf (mode n)) := by
  rw [recover_energy,pairAt_label,ofLabel_eval]
  exact half_gradient n z

#print axioms recover_energy
#print axioms energy_response
end Erase
end ADM.Quantum.NormalField
