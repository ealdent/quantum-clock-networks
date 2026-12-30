import TorusMovingTangent
import TorusMotionFlowCost

/-! # Bregman energy before identifying the tangent -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

def remainder (b : Gauge u) (d z : Input) :=
  avg (coefficient b z * kin (g (u.core z)).q (momentum u d z) (momentum u d z)) -
  Curv.gap b d z + avg (pair (mixed b d z) (momentum u d z)) + movingRest b d z +
  avg (pair (momentum u d z) (lie chart (wind b z) (displacement d z)))

def corrected (b : Gauge u) (d z : Input) := remainder b d z + shearGap d z

theorem increment (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    u.H d - u.H z = exp z.1 * (tangent b z (d-z) + remainder b d z) := by
  rw [pressure_energy b hd hr,pressure_energy b hz (z:=z) rfl,← mul_sub,← map_sub,
    pressure_diff b hd hz]
  simp only [map_add,mul_sub (mass b z),map_sub,test_momentum b hd hz hr]
  unfold tangent remainder movingRest Curv.gap Curv.A Curv.m
  simp only [mass,displacement,free,Prod.snd_sub,Prod.fst_sub]
  ring

theorem tangent_zero (b : Gauge u) (z : Input) : tangent b z 0 = 0 := by
  simpa only [zero_smul,zero_mul] using tangent_smul b z 0 0

theorem diag (b : Gauge u) (hz : Ball s u.t z) : remainder b z z = 0 := by
  have h := increment b hz hz rfl
  rw [sub_self,sub_self,tangent_zero,zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne'

theorem shear_smul (z e : Input) (r : ℝ) :
    shearGap (z + r • e) z = r^2 * shearGap e 0 := by
  simp only [shearGap,qGap,pGap,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    Prod.snd_zero,Prod.fst_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    add_sub_cancel_left,sub_zero,mul_pow,Finset.mul_sum,mul_add]

#print axioms increment
#print axioms tangent_zero
#print axioms diag
#print axioms shear_smul

end ADM.Quantum.Motion.Moving
