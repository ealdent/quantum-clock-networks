import LapseDressSolo

/-! # The adapted bounded insertion for a power of the volume -/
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

def scale (f : Law B w) := metric.v * Bounded.reciprocal B f.pos

theorem scale_law : Law (scale f) (-(1+w)) := by
  rw [show -(1+w) = -1 + -w by ring]
  exact vol.mul f.inv

theorem scale_value (z : Q) (x : Point) :
    atQ z x (scale f) = atQ z x metric.v / atQ z x B := by
  rw [scale,map_mul,at_reciprocal,div_eq_mul_inv]

theorem scale_velocity (z : Q) (x : Point) (h : Fields J) :
    dotQ z x h (scale f) = (1+w) * (atQ z x B)⁻¹ * dotQ z x h metric.v := by
  have he := (scale_law f).diff z x h
  rw [scale_value] at he
  apply mul_left_cancel₀ (Cap.positive_v z x).ne'
  rw [he,div_eq_mul_inv]
  ring

def screen (f : Law B w) : L :=
  Bounded.reciprocal (1+scale f) (Bounded.plus _ (scale_law f).pos)

def reading (z : Q) := region.read z (screen f)
def test (p : R) := region.constant p * screen f
def coeff (z : Q) :=
  (1+w) • (region.read z (Bounded.reciprocal B f.pos) * reading f z ^ 2)

theorem read_test (z : Q) (p : R) :
    region.calculus.value z (test f p) = avg (p * reading f z) := by
  change avg (region.read z (test f p)) = _
  rw [test,map_mul,Region.read_const,reading]

theorem reading_eval (z : Q) (x : Point) :
    eval x (reading f z) = Cap.a (atQ z x (scale f)) := by
  change atQ z x (screen f) = _
  rw [screen,at_reciprocal,map_add,map_one,Cap.a]

theorem screen_velocity (z : Q) (h : Fields J) :
    region.velocity z (screen f) h = -coeff f z * region.velocity z metric.v h := by
  apply eval_ext
  intro x
  rw [map_mul,map_neg,coeff,map_smul,smul_eq_mul,map_mul,map_pow,reading_eval,Cap.a]
  change dotQ z x h (screen f) =
    -((1+w) * (atQ z x (Bounded.reciprocal B f.pos) * _)) * dotQ z x h metric.v
  rw [screen,dot_reciprocal,Bounded.dot_add,dot_one,zero_add,map_add,map_one,
    scale_velocity,at_reciprocal]
  simp only [inv_pow,div_eq_mul_inv]
  ring

theorem euler (z : Q) (p : R) :
    region.mom z (test f p) = pack (volumeCovector z (-p * coeff f z)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro u hu
  rw [test,Region.velocity_mul,Region.velocity_const,Region.read_const,
    zero_mul,zero_add,screen_velocity,velocity_v,project_pack _ hu,
    unpack_pack,Symbol.test,volume_contract]
  rw [show p * (-coeff f z * (g z).dv (both (g z).b u.1)) =
    -p * coeff f z * (g z).dv (both (g z).b u.1) by ring]
  rfl

#print axioms scale_law
#print axioms scale_value
#print axioms scale_velocity
#print axioms read_test
#print axioms reading_eval
#print axioms screen_velocity
#print axioms euler

end ADM.LapseShell.Dressing
