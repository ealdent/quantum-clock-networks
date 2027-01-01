import TorusAntiWickBase
import TorusQuantumBase
import TorusAtlas

/-! # Exact rectangular phase volume for two oscillator quadratures -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

def rectangle (x y : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc (-x) x ×ˢ Icc (-y) y)

theorem rectangle_meas (x y : ℝ) : MeasurableSet (rectangle x y) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage
    Complex.measurableEquivRealProd.measurable

theorem mem_rectangle {z : ℂ} {x y : ℝ} :
    z ∈ rectangle x y ↔ |z.re| ≤ x ∧ |z.im| ≤ y := by
  simp only [abs_le]
  rfl

theorem rectangle_volume (x y : ℝ) :
    volume (rectangle x y) = ENNReal.ofReal (2*x)*ENNReal.ofReal (2*y) := by
  unfold rectangle
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  ring_nf

#print axioms rectangle_volume

end ADM.Quantum.TorusPhase
