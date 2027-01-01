import TorusPhaseMix
import TorusPhaseRectangle

/-! # Cutoff boxes on all five homogeneous and both wave quadratures -/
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

def cell (d w t : ℝ) : Set ℂ := rectangle (w*t / (√2*d)) (t / (√2*d*w))

theorem cell_meas (d w t : ℝ) : MeasurableSet (cell d w t) := rectangle_meas _ _

theorem cell_volume {d w t : ℝ} (hd : 0 < d) (hw : 0 < w) (ht : 0 ≤ t) :
    volume (cell d w t) = ENNReal.ofReal (2*t^2/d^2) := by
  rw [cell,rectangle_volume,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

def weight (a : Mode S) : ℝ := match a with
  | .inl _ => ρ.val
  | .inr (i,true) => b.width i.val
  | .inr (i,false) => (b.width i.val)⁻¹

def size (a : Mode S) : ℝ := match a with
  | .inl _ => 1
  | .inr (i,_) => envelope (LatticeCharge.idx i.val 0)

theorem weight_pos (a : Mode S) : 0 < weight b ρ a := by
  rcases a with i|⟨i,z⟩
  · exact ρ.property
  cases z
  · exact inv_pos.mpr (b.pos _)
  · exact b.pos _

theorem size_pos (a : Mode S) : 0 < size a := by
  rcases a with i|⟨i,z⟩
  · exact zero_lt_one
  exact LatticeAtlas.envelope_pos _

def box (S : Finset Site) (t : ℝ) : Set (Mode S → ℂ) :=
  mix S ⁻¹' Set.univ.pi fun a => cell b.unit (weight b ρ a) (t * size a)

#print axioms cell_volume
#print axioms weight_pos
#print axioms size_pos

end ADM.Quantum.TorusPhase
