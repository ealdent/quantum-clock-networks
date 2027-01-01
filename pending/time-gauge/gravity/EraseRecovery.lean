import EraseConformal
import EraseBracket
import ConformalIntegrated

/-! # Reconstructing the spatial gradient from contractions alone
All inputs to the five directions below are ultralocal. The only
force supplied is a single integrated functional. The recovered
observable is independent of the scalar field and of all additions
satisfying Conformal.NoGrad.
-/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

def push (a : L) : Module.End ℝ Integrated := pairAt 1 (ofLabel a)

theorem push_label (a b : L) : push a (ofLabel b) = ofLabel (Γ a b) :=
  pairAt_label 1 a b

def unitAction (x : Integrated) := (-8:ℝ) • push metric.v x
def volumeAction (x : Integrated) := (-4:ℝ) • push squareDensity x
def halfAction (x : Integrated) := (-16/3:ℝ) • push (metric.v * halfDensity) x

def ratioAction (x : Integrated) :=
  (32/5:ℝ) •
    (push squareDensity (push (metricTrace * metric.w) x) -
      push (metricTrace * metric.w) (push squareDensity x) - push metricTrace x)

def traceAction (x : Integrated) :=
  (8:ℝ) • push (metric.v * metricTrace) x - (32:ℝ) •
    (push squareDensity (push metricTrace x) - push metricTrace (push squareDensity x))

theorem unit_action (a : L) : unitAction (ofLabel a) = ofLabel (Conformal.Z 1 a) := by
  rw [unitAction,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ofLabel_eval,gamma_conformal_one]
  ring

theorem volume_action (a : L) :
    volumeAction (ofLabel a) = ofLabel (Conformal.Z metric.v a) := by
  rw [volumeAction,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ofLabel_eval,gamma_conformal_v]
  ring

theorem half_action (a : L) :
    halfAction (ofLabel a) = ofLabel (Conformal.Z halfDensity a) := by
  rw [halfAction,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ofLabel_eval,gamma_conformal_half]
  ring

theorem ratio_action (a : L) :
    ratioAction (ofLabel a) = ofLabel (Conformal.Z (metricTrace * metric.w) a) := by
  simp only [ratioAction,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,ofLabel_eval,bracket_ratio]
  ring

theorem trace_action (a : L) :
    traceAction (ofLabel a) = ofLabel (Conformal.Z metricTrace a) := by
  simp only [traceAction,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,ofLabel_eval,bracket_trace]
  ring

def polarHalf (x : Integrated) :=
  halfAction (halfAction x) - volumeAction (unitAction x) - (3/2:ℝ) • volumeAction x

def polarMixed (x : Integrated) :=
  volumeAction (ratioAction x) - traceAction (unitAction x) + traceAction x

theorem polarHalf_eq (a : L) :
    polarHalf (ofLabel a) = ofLabel (Conformal.extract a) := by
  simp only [polarHalf,half_action,volume_action,unit_action,Conformal.extract,
    Conformal.integrated_sub,map_smul]

theorem polarMixed_eq (a : L) :
    polarMixed (ofLabel a) = ofLabel (Conformal.mix a) := by
  simp only [polarMixed,ratio_action,volume_action,trace_action,unit_action,
    Conformal.mix,Conformal.integrated_sub,map_add]
  rfl


def recoverGradient (x : Integrated) :=
  (1/8:ℝ) • (push metricTrace (polarHalf x) + (1/8:ℝ) • polarMixed x)

theorem recover_force {a : L} (ha : Conformal.NoGrad a) :
    recoverGradient (ofLabel (a - 2 * Conformal.curvature)) =
      ofLabel (gradientTest halfDensity) := by
  have k (b : L) : ofLabel (-(8*b)) = (-8:ℝ) • ofLabel b := by
    have e : -(8*b) = (-8:ℝ) • b := by rw [Algebra.smul_def,map_neg,map_ofNat]; ring
    rw [e,map_smul]
  rw [recoverGradient,polarHalf_eq,polarMixed_eq,Conformal.extract_eq,Conformal.mix_eq,
    Conformal.polar_force _ _ ha,Conformal.polar_force _ _ ha,k,k,map_smul,push_label]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,ofLabel_eval,trace_gradient_value]
  change (1/8:ℝ) * (-8 * (-region.calculus.value z (gradientTest halfDensity) -
      (1/8:ℝ) * region.calculus.value z Conformal.cross) +
    1/8 * (-8 * region.calculus.value z Conformal.cross)) = _
  ring

theorem recover_mode {a : L} (ha : Conformal.NoGrad a) (n : ℕ) (z : Q) :
    (pairAt 1 (recoverGradient (ofLabel (a - 2 * Conformal.curvature)))
      (ofLabel (smearedHalf (mode n)))).val z =
      (-3/16 * (n:ℝ)^2) * region.calculus.value z (smearedHalf (mode n)) := by
  rw [recover_force ha,pairAt_label,ofLabel_eval]
  exact half_gradient n z

#print axioms unit_action
#print axioms volume_action
#print axioms half_action
#print axioms ratio_action
#print axioms trace_action
#print axioms recover_force
#print axioms recover_mode
end Erase
end ADM.Quantum.NormalField
