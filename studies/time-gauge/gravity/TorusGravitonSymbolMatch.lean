import TorusGravitonSymbolPlanes

/-! # Exact matching of the two opposite traveling waves to the physical oscillator -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
open TorusAtlas.Clip (normalize compress denormalize single)

theorem positions_eq (β : ScaleTT.Frame) (i : Site) (z : Labels) :
    sqLength (positions β i z) = (β.unit / β.width i)^2 *
      (‖z (left i)‖^2 + ‖z (right i)‖^2 + 2*(z (left i)*z (right i)).re) := by
  simp [positions,sqLength,left,right,sumLabel,diffLabel,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.mul_re]
  ring

theorem momenta_eq (β : ScaleTT.Frame) (i : Site) (z : Labels) :
    sqLength (momenta β i z) = (β.unit * β.width i)^2 *
      (‖z (left i)‖^2 + ‖z (right i)‖^2 - 2*(z (left i)*z (right i)).re) := by
  simp [momenta,sqLength,left,right,sumLabel,diffLabel,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.mul_re]
  ring

theorem width_sq (hm : Matched s β) (i : Site) :
    β.width i ^ 2 = exp (2*s) * (siteFreq i/2) := by
  rw [hm i,width,mul_pow,Real.sq_sqrt (div_nonneg (siteFreq_pos i).le (by norm_num)),
    two_mul,Real.exp_add,sq]

theorem position_factor (hm : Matched s β) (i : Site) (t : ℝ) :
    exp (s+t) * siteFreq i ^ 2 / 4 * (β.unit / β.width i)^2 =
      β.unit^2 * exp (-s) * siteFreq i / 2 * exp t := by
  have he := siteFreq_pos i
  rw [div_pow,width_sq hm i,Real.exp_add,Real.exp_neg,two_mul,Real.exp_add]
  field_simp
  ring

theorem momentum_factor (hm : Matched s β) (i : Site) (t : ℝ) :
    exp (-3*(s+t)) * (β.unit * β.width i)^2 =
      β.unit^2 * exp (-s) * siteFreq i / 2 * exp (-3*t) := by
  rw [mul_pow,width_sq hm i,
    show exp (-3*(s+t)) * (β.unit ^ 2 * (exp (2*s) * (siteFreq i/2))) =
      (exp (-3*(s+t)) * exp (2*s)) * (β.unit ^ 2 * (siteFreq i/2)) by ring,← Real.exp_add,
    show -3*(s+t)+2*s = -s + (-3*t) by ring,Real.exp_add]
  ring

theorem matched_form (hm : Matched s β) (c : ℝ) (i : Site) (t : ℝ) (z : Labels) :
    quadratic c (s+t) i (sqLength (positions β i z)) (sqLength (momenta β i z)) =
      β.hbar * form (gain s c i) t (z (left i)) (z (right i)) := by
  rw [positions_eq,momenta_eq,quadratic,
    ← mul_assoc _ ((β.unit / β.width i)^2),position_factor hm i,
    ← mul_assoc _ ((β.unit * β.width i)^2),momentum_factor hm i,
    form,A,B,gain,ScaleTT.Frame.hbar]
  ring

#print axioms positions_eq
#print axioms momenta_eq
#print axioms width_sq
#print axioms position_factor
#print axioms momentum_factor
#print axioms matched_form

end ADM.Quantum.Osgood.Pair
