import GowdyAllStates

/-! # The area label returned by the raw ultraviolet statistic is scalar

For each fixed choice t of conversion units the spectral projector
of any Borel reading set B is I if t ∈ B and 0 otherwise. -/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory Set Position₂ UV
open Weyl (Time)
open scoped ENNReal Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 205000

theorem base_read (t : Time) :
    ∀ᵐ z ∂Position₂.base, readRadii (adjusted (rawUnits t) (amplitudes z)) = t.val := by
  have h := pair_recovered t.property t.property
  have hm : Measurable pairReading := measurable_readRadii.comp measurable_radii
  rw [← raw_law t t,launch,ae_map_iff (convert_measurable (rawUnits t)).aemeasurable
    (measurableSet_eq_fun hm (measurable_const (a := t.val)))] at h
  filter_upwards [h] with z hz
  have he := congrFun (radius_eq (rawUnits t)) z
  change radii (convert (rawUnits t) z) = _ at he
  exact (congrArg readRadii he).symm.trans hz

theorem read_scalar (t : Time) {B : Set ℝ} (hb : MeasurableSet B) (x : fixed) :
    radial (rawUnits t) (measurable_readRadii hb) x =
      B.indicator (fun _ => x) t.val := by
  apply Subtype.ext
  apply observe.injective
  apply Lp.ext
  rw [radial,event_val]
  let C := amplitudes ⁻¹' (adjusted (rawUnits t) ⁻¹' (readRadii ⁻¹' B))
  have hc : MeasurableSet C :=
    amplitudes_measurable ((adjusted_measurable _) (measurable_readRadii hb))
  have he : ∀ᵐ z ∂Position₂.base, z ∈ C ↔ t.val ∈ B := by
    filter_upwards [base_read t] with z hz
    change readRadii (adjusted (rawUnits t) (amplitudes z)) ∈ B ↔ _
    rw [hz]
  by_cases ht : t.val ∈ B
  · rw [Set.indicator_of_mem ht]
    filter_upwards [project_ae hc x.val,he] with z hz hz'
    exact hz.trans (Set.indicator_of_mem (hz'.mpr ht) _)
  · rw [Set.indicator_of_notMem ht]
    change _ =ᵐ[Position₂.base] ⇑(observe (0 : Sector))
    rw [map_zero]
    filter_upwards [project_ae hc x.val,he,Lp.coeFn_zero ℂ 2 Position₂.base] with z hz hz' h₀
    exact (hz.trans (Set.indicator_of_notMem (fun h => ht (hz'.mp h)) _)).trans h₀.symm

#print axioms base_read
#print axioms read_scalar
end ADM.Gowdy.Physical
