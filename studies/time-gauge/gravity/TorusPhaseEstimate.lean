import TorusPhaseVolume
import TorusPhaseSupport

/-! # Operator cost of restricting the full symbol to the analytic ball -/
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

open TorusAtlas (includeFinite Ball)
open LatticeCharge (idx)

def siteFactor (t d : ℝ) (i : Site) := (2*(t*envelope (idx i 0))^2/(π*d^2))^2

def amount (S : Finset Site) (t d : ℝ) : ℝ :=
  (2*t^2/(π*d^2))^5 * ∏ i ∈ S, siteFactor t d i

theorem area_formula {t : ℝ} (ht : 0 ≤ t) (S : Finset Site) :
    (area (Mode S)).real (box b ρ S t) = amount S t b.unit := by
  rw [box_area b ρ S ht,Fintype.prod_sum_type,Fintype.prod_prod_type]
  unfold amount
  congr 1
  · simp [size,ScaleTT.Frame.hbar,div_pow]
  · rw [Finset.prod_subtype S (p:=(· ∈ S)) (fun _ => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => by
      simp [size,siteFactor,pow_two,ScaleTT.Frame.hbar,div_mul_div_comm]

theorem chart_estimate {t : ℝ} (ht : 0 < t)
    (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hs : ∀ z, f z ≠ 0 → Ball s t (includeFinite S (decode b ρ S (r,z)))) :
    ‖operator f hf hC‖ ≤ C * amount S t b.unit := by
  rw [← area_formula b ρ ht.le]
  exact operator_area f hf hC (box_finite b ρ S ht.le) fun z hz =>
    Classical.byContradiction fun h => hz (supported b ρ (hs z h))

#print axioms area_formula
#print axioms chart_estimate

end ADM.Quantum.TorusPhase
