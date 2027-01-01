import LapseDressTest

/-! # The exact square of the exponent in the dressed contact -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {B : L} {w : ℝ} (f : Law B w)
open MovingGauge.Horizontal.Kinetic

def gamma (z : Q) := region.read z (scale f) * reading f z ^ 4

theorem product (z : Q) (l p r : R) :
    l * region.read z B * (-p * coeff f z) * (-r * coeff f z) * (g z).v =
      (1+w)^2 • (l*p*r*gamma f z) := by
  have he : region.read z B * region.read z (Bounded.reciprocal B f.pos) = 1 := by
    rw [← map_mul,mul_comm,reciprocal_mul,map_one]
  rw [gamma,scale,map_mul (region.read z) metric.v,read_v,coeff]
  apply eval_ext
  intro x
  have he' := congrArg (eval x) he
  simp only [map_mul,map_smul,map_neg,map_pow,map_one,smul_eq_mul] at he' ⊢
  linear_combination
    (eval x l * eval x p * eval x r * (1+w)^2 * eval x (g z).v *
      eval x (region.read z (Bounded.reciprocal B f.pos)) * eval x (reading f z)^4) * he'

def grad (z : Q) (p : R) := unpack (region.mom z (test f p))

theorem kinetic (z : Q) (l p r : R) :
    -2 * avg (Symbol.contract (grad f z p)
      (Symbol.A (g z) (l*region.read z B) (grad f z r))) =
      (3/4) * (1+w)^2 * avg (l*p*r*gamma f z) := by
  rw [grad,grad,euler,euler,unpack_pack,unpack_pack,volume_pair,product,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem positive (z : Q) (x : Point) : 0 < eval x (gamma f z) := by
  rw [gamma,map_mul,map_pow,reading_eval]
  exact mul_pos ((scale_law f).pos z x) (pow_pos (Cap.a_pos ((scale_law f).pos z x).le) _)

theorem bounded (z : Q) (x : Point) : eval x (gamma f z) ≤ 1 := by
  rw [gamma,map_mul,map_pow,reading_eval]
  exact Cap.c_le ((scale_law f).pos z x).le

#print axioms product
#print axioms kinetic
#print axioms positive
#print axioms bounded

end ADM.LapseShell.Dressing
