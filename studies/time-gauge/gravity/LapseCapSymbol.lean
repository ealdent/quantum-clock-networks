import LapseCapInsertion

/-! # Both sides of the gravitational bracket for the bounded test -/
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

theorem kinetic (z : Q) (N p q : R) :
    -2 * avg (Symbol.contract (covector z p) (Symbol.A (g z) N (covector z q))) =
      (3/4:ℝ) * avg (N*p*q * ((g z).v * α z ^ 4)) := by
  rw [covector_eq,covector_eq,volume_pair,map_smul,smul_eq_mul,
    show N * (-p * α z ^ 2) * (-q * α z ^ 2) * (g z).v =
      N*p*q * ((g z).v * α z ^ 4) by ring]
  ring

theorem local_symbol (z : Q) (N p : R) :
    Symbol.A (g z) N (covector z p) = Symbol.A (g z) 1 (covector z (N*p)) := by
  rw [covector_eq,covector_eq,volume_symbol,volume_symbol,one_mul,
    show N * (-p * α z ^ 2) = -(N*p) * α z ^ 2 by ring]

/-- The actual field-dependent shift on the unsmeared cap density. -/
def current (l N : R) : L :=
  -scalar^2 * densityRate region.space
    (metric.metricShift (region.constant l) (region.constant N)) metric.v

theorem read_current (z : Q) (l N : R) : region.read z (current l N) =
    -α z ^ 2 * densityRate chart ((g z).metricShift l N) (g z).v := by
  rw [current,map_mul,map_neg (region.read z) (scalar^2),map_pow]
  simp only [map_mul,α,densityRate,map_add,
    Electric.Chart.dir,Electric.Chart.div,map_sum,Region.read_space,read_v,read_metricShift]

theorem deformation (z : Q) (l N p : R) :
    region.calculus.value z ((deform l N).S (insertion p)) =
      avg (p * region.read z (current l N)) := by
  rw [(deform l N).value,deform_X]
  change Wheeler.pairing (region.mom z (insertion p)) (pack (Symbol.v (g z) (phi z) ((g z).metricShift l N))) = _
  rw [momentum,pairing_pack,Symbol.test,volume_contract,read_current]
  change avg (-p * α z ^ 2 * (g z).dv ((g z).shiftT ((g z).metricShift l N))) = _
  rw [Metric.vol_rate]
  congr 1
  ring
#print axioms kinetic
#print axioms local_symbol
#print axioms read_current
#print axioms deformation

end ADM.LapseShell.Cap
