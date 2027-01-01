import TorusPhaseBox

/-! # Exact coherent phase volume, independent of the widths -/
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

theorem volume_box (S : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    volume (box b ρ S t) = ∏ a : Mode S, ENNReal.ofReal (2*(t*size a)^2/b.unit^2) := by
  have h : MeasurableSet (Set.univ.pi fun a : Mode S =>
      cell b.unit (weight b ρ a) (t*size a)) :=
    MeasurableSet.univ_pi fun _ => cell_meas _ _ _
  rw [box,(preserving S).measure_preimage h.nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun a _ => cell_volume b.positive
    (weight_pos b ρ a) (mul_nonneg ht (size_pos a).le)

theorem box_finite (S : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    volume (box b ρ S t) ≠ ⊤ := by
  rw [volume_box b ρ S ht]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem box_area (S : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    (area (Mode S)).real (box b ρ S t) =
      ∏ a : Mode S, 2*(t * size a)^2 / (π*b.hbar) := by
  rw [area_real,Measure.real,volume_box b ρ S ht,ENNReal.toReal_prod]
  rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity),ScaleTT.Frame.hbar]
  ring

#print axioms box_area
#print axioms box_finite

end ADM.Quantum.TorusPhase
