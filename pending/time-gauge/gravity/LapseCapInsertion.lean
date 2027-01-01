import LapseCapDichotomy
import HorizontalGaugeScalar

/-! # The bounded insertion and its exact Euler derivative in the ADM algebra -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400
open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

theorem positive_v : Positive metric.v := by
  intro z x
  change 0 < eval x (region.read z metric.v)
  rw [read_v]
  exact g_positive z x

/-- Reciprocal in the local ADM algebra, with the constant reference density
represented in the torus chart. -/
def scalar : L :=
  MovingGauge.Horizontal.Kinetic.Bounded.reciprocal (1+metric.v) (plus metric.v positive_v)

def α (z : Q) := region.read z scalar

def insertion (p : R) : L := region.constant p * scalar

theorem α_eval (z : Q) (x : Point) : eval x (α z) = a (eval x (g z).v) := by
  change atQ z x scalar = _
  rw [scalar,at_reciprocal,map_add,map_one]
  change (1 + eval x (region.read z metric.v))⁻¹ = _
  rw [read_v,a]

theorem α_unit (z : Q) : (1+(g z).v)*α z = 1 := by
  apply eval_ext
  intro x
  rw [map_mul,map_one,map_add,map_one,α_eval,a,mul_inv_cancel₀]
  exact (add_pos zero_lt_one (g_positive z x)).ne'

theorem α_rate (z : Q) (h : Fields J) :
    region.velocity z scalar h = -(α z)^2 * region.velocity z metric.v h := by
  apply eval_ext
  intro x
  rw [map_mul,map_neg,map_pow,α_eval,a]
  change dotQ z x h scalar = _
  rw [scalar,dot_reciprocal,MovingGauge.Horizontal.Kinetic.Bounded.dot_add,dot_one,zero_add,map_add,map_one]
  simp only [dotQ,atQ,AlgHom.comp_apply,read_v,inv_pow,div_eq_mul_inv]
  ring

theorem value (z : Q) (p : R) :
    region.calculus.value z (insertion p) = avg (p * α z) := by
  change avg (region.read z (insertion p)) = _
  rw [insertion,map_mul,Region.read_const,α]

def covector (z : Q) (p : R) := unpack (region.mom z (insertion p))

theorem momentum (z : Q) (p : R) :
    region.mom z (insertion p) = pack (volumeCovector z (-p * α z ^ 2)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro u hu
  rw [insertion,Region.velocity_mul,Region.velocity_const,Region.read_const,
    zero_mul,zero_add,α_rate,velocity_v,project_pack _ hu,unpack_pack,Symbol.test,volume_contract]
  rw [show p * (-(α z)^2 * (g z).dv (both (g z).b u.1)) =
    -p * α z ^ 2 * (g z).dv (both (g z).b u.1) by ring]
  rfl

theorem covector_eq (z : Q) (p : R) :
    covector z p = volumeCovector z (-p * α z ^ 2) := by
  rw [covector,momentum,unpack_pack]
#print axioms positive_v
#print axioms α_eval
#print axioms α_unit
#print axioms α_rate
#print axioms value
#print axioms momentum
#print axioms covector_eq

end ADM.LapseShell.Cap
