import GowdyRadialEvent
import GowdyCauchyInstability

/-! # The exact raw reading and the reconstructed metric for every vector

The reference Gaussian dominates all position laws in the chosen
sector. The raw tail label and the failure of classical reconstruction
are therefore independent of the choice of state.
-/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory Filter Set Position₂ UV Product
open Weyl (Time)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000

theorem vacuum_base : born (observe vacuumKet) = Position₂.base := by
  have he : (fun z => ENNReal.ofReal (‖observe vacuumKet z‖^2)) =ᵐ[Position₂.base] (1 : Config → ℝ≥0∞) := by
    filter_upwards [observe_reference] with z hz
    change ENNReal.ofReal (‖observe (ket (reference Position₂.h)) z‖^2) = 1
    simp only [hz,norm_one,one_pow,ENNReal.ofReal_one]
  exact (withDensity_congr_ae he).trans withDensity_one

theorem launch (t : Time) : distribution t t = Position₂.base := by
  rw [distribution,state_val,identity,vacuum_base]

def rawDistribution (t : Time) (x : Sector) :=
  (born (observe x)).map (convert (rawUnits t))

theorem raw_dominated (t : Time) (x : Sector) : rawDistribution t x ≪ bothQ t t := by
  have he : born (observe x) ≪ Position₂.base := withDensity_absolutelyContinuous Position₂.base (fun z => ENNReal.ofReal (‖observe x z‖^2))
  rw [← raw_law t t,launch]
  exact he.map (convert_measurable _)

theorem all_read (t : Time) (x : Sector) :
    ∀ᵐ z ∂rawDistribution t x, pairReading z = t.val :=
  (raw_dominated t x).ae_le (pair_recovered t.property t.property)

theorem raw_radius_probability (t : Time) (x : fixed) {B : Set Tower} (hb : MeasurableSet B) :
    ((rawDistribution t x.val).map radii).real B =
      ‖radial (rawUnits t) hb x‖^2 := by
  rw [Measure.real,rawDistribution,Measure.map_map measurable_radii (convert_measurable _),
    radius_eq,← Measure.map_map (adjusted_measurable _) amplitudes_measurable,
    Measure.map_apply (adjusted_measurable _) hb]
  unfold radial
  rw [event_probability _ _,ENNReal.toReal_ofReal (sq_nonneg _)]

open Cauchy

theorem all_instability (t : Time) (x : Sector) :
    ∀ᵐ z ∂rawDistribution t x, ∀ (θ : Tower) (e : Paired), finitePower e →
      ∀ (D : ℕ → Cauchy.Data) (c : ℕ → ℝ) (φ γ : ℕ → Field),
      (∀ j, Development (D j) t (c j) (φ j) (γ j)) →
      Approximates D (UV.turn θ z + e) →
      ∀ a b : ℝ, 0 < a → a < b →
        Tendsto (fun j => total (γ j) b 0 - total (γ j) a 0) atTop atTop ∧
        UnboundedRatio (fun j => metric (φ j) (γ j)) a b :=
  (raw_dominated t x).ae_le (gaussian_instability t.property t.property)

theorem all_truncations (t : Time) (x : Sector) :
    ∀ᵐ z ∂rawDistribution t x, ∀ (θ : Tower) (e : Paired), finitePower e →
      ∀ c : ℕ → ℝ, let w := UV.turn θ z + e
      let D := truncated w
      let φ := fun j => (D j).solution t
      let γ := fun j => (D j).gamma t (c j)
      Approximates D w ∧ (∀ j, Development (D j) t (c j) (φ j) (γ j)) ∧
      ∀ a b : ℝ, 0 < a → a < b →
        Tendsto (fun j => total (γ j) b 0 - total (γ j) a 0) atTop atTop ∧
        UnboundedRatio (fun j => metric (φ j) (γ j)) a b :=
  (raw_dominated t x).ae_le (gaussian_truncations t.property t.property)

#print axioms vacuum_base
#print axioms raw_dominated
#print axioms all_read
#print axioms raw_radius_probability
#print axioms all_instability
#print axioms all_truncations
end ADM.Gowdy.Physical
