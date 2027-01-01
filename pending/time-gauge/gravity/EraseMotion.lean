import EraseWeights
import NormalWeights

/-! # Two first variations used in the commutator of metric step fields -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

open Conformal

theorem velocity_square (z : Q) (a : L) :
    region.velocity z a (step squareDensity z) =
      (-1/4:ℝ) • region.read z (Z metric.v a) := by
  have e : step squareDensity z =
      (-1/4:ℝ) • region.atPoint z (Conformal.field metric.v) := by
    funext j
    rw [← read_X, X_square, Pi.smul_apply]
    change _ = (-1/4:ℝ) • region.read z (Conformal.field metric.v j)
    rw [field_eq]
    apply eval_ext
    intro x
    simp only [constR,map_mul,map_smul,map_ofNat,AlgHom.commutes,smul_eq_mul,
      Algebra.algebraMap_self,RingHom.id_apply]
    ring
  rw [e,map_smul,read_Z]

theorem d_left (z : Q) (a : L) (j : J) :
    region.fieldD z (X a) (step squareDensity z) j =
      (-1/4:ℝ) • region.read z (Z metric.v (X a j)) :=
  velocity_square z _

theorem d_right (z : Q) (a : L) (hn : step a z none = 0) (j : J) :
    region.fieldD z (X squareDensity) (step a z) j =
      (-1/2:ℝ) • (region.velocity z metric.v (step a z) * region.read z (base j)
                + (g z).v * region.read z (X a j)) := by
  change region.velocity z (X squareDensity j) (step a z) = _
  rw [X_square,Region.velocity_mul,Region.velocity_real,zero_mul,zero_add,
    Region.velocity_mul,velocity_base _ _ _ hn,read_v,read_X,Algebra.smul_def]
  rw [show region.read z (constR L (-1/2)) = algebraMap ℝ R (-1/2) from
    (region.read z).commutes _]

theorem ratio_v (z : Q) :
    region.velocity z metric.v (step (metricTrace * metric.w) z) =
      (1/8:ℝ) • region.read z (metricTrace * metric.w) := by
  have e : step (metricTrace * metric.w) z =
      Contact.fieldMult J (region.read z metricTrace) (step metric.w z) +
      Contact.fieldMult J (region.read z metric.w) (step metricTrace z) := by
    funext j
    rw [← read_X, X_mul ultra_trace Half.reciprocal_density.ultra]
    simp only [map_add,map_mul (region.read z),read_X,Pi.add_apply,Contact.fieldMult_apply]
  rw [e,map_add,Half.volume_density.ultra,Half.volume_density.ultra,
    confW,conf_v,trace_v,map_mul (region.read z),read_w,read_metricTrace]
  apply eval_ext
  intro x
  have h := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at h
  simp only [map_add,map_mul,map_smul,map_neg,map_pow,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination 3/8 * eval x (pair (g z).q delta) * eval x (g z).w * h

theorem trace_zero (z : Q) : step metricTrace z none = 0 := by
  rw [← read_X,X_trace_zero,map_zero]

theorem ratio_zero (z : Q) : step (metricTrace * metric.w) z none = 0 := by
  rw [← read_X,X_ratio,X_trace_zero]
  simp only [base,pack,mul_zero,add_zero,map_zero]

#print axioms d_left
#print axioms d_right
#print axioms ratio_v
end Erase
end ADM.Quantum.NormalField
