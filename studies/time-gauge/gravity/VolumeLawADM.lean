import VolumeLawProbability
import VolumeLawMetric
import VariationCell

/-! # The obstruction on the actual ADM configuration space
Normalize separately at each geometry. There is no hypothesis on the
expected total volume, its inverse, or the action of any quantum operator.
-/
noncomputable section
namespace ADM.VolumeLaw
open TorusSpace Quantum MeasureTheory Filter Probe
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

variable {u : ℝ}

theorem positive_total (z : Q) : 0 < avg (g z).v := avg_pos _ (g_positive z)

private theorem nonnegative_avg (f : R) (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases hp : ∃ x, 0 < eval x f
  · obtain ⟨x,hx⟩ := hp
    exact (avg_pos_of_point _ h x hx).le
  push_neg at hp
  have he : f = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (hp x) (h x)
  rw [he,map_zero]

def normalized (z : Q) : State where
  read := {
    toFun := fun f => avg (f * (g z).v) / avg (g z).v
    map_add' := fun f k => by rw [add_mul,map_add,add_div]
    map_smul' := fun t f => by rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_div_assoc]; rfl }
  one := by
    change avg (1 * (g z).v) / avg (g z).v = 1
    rw [one_mul,div_self (positive_total _).ne']
  positive f h := div_nonneg (nonnegative_avg _ fun x => by
    rw [map_mul]
    exact mul_nonneg (h x) (g_positive z x).le) (positive_total z).le

theorem normalized_read (z : Q) (f : R) :
    (normalized z).read f = avg (f * (g z).v) / avg (g z).v := rfl

theorem normalized_smeared (z : Q) (f : R) :
    (normalized z).read f =
      region.calculus.value z (smearedVolume f) / region.calculus.value z metric.v := by
  rw [normalized_read,volume_value,← smeared_one,volume_value,one_mul]

theorem normalized_strict (z : Q) {f : R} (h : ∀ x, 0 ≤ eval x f)
    (x : Point) (hx : 0 < eval x f) : 0 < (normalized z).read f := by
  rw [normalized_read]
  refine div_pos (avg_pos_of_point _ (fun y => ?_) x ?_) (positive_total z)
  · rw [map_mul]
    exact mul_nonneg (h y) (g_positive z y).le
  · rw [map_mul]
    exact mul_pos hx (g_positive z x)

theorem geometry_strict (hp : 0 < u) (hu : |u| < 1) (z : Q) :
    floorBound u < loss hu (normalized z) := by
  have h := normalized_strict z (surplus_nonneg hp hu) 0 (surplus_pos hp hu)
  rw [surplus_eq] at h
  apply lt_max_iff.mpr
  by_cases k : floorBound u < gap hu (normalized z) east
  · exact Or.inl (lt_of_lt_of_le k (le_abs_self _))
  · exact Or.inr (lt_of_lt_of_le (by linarith : floorBound u < gap hu (normalized z) north)
      (le_abs_self _))

/-- Active pushforward of the metric is pullback by the inverse map. -/
def pushConfig (hu : |u| < 1) (a : ℝ) := pullConfig (neg_valid hu) a

theorem covariance (hu : |u| < 1) (a : ℝ) (z : Q) :
    normalized (pushConfig hu a z) = State.push hu a (normalized z) := by
  apply State.ext
  intro f
  rw [State.push_apply,normalized_read,normalized_read,pushConfig,pullConfig_integral]
  have e := pullConfig_smeared hu a (pullConfig (neg_valid hu) a z) f
  rw [pullConfig_inverse] at e
  rw [e]

theorem push_read (hu : |u| < 1) (a : ℝ) (z : Q) (f : R) :
    (normalized (pushConfig hu a z)).read f = (normalized z).read (pull hu a f) := by
  rw [covariance,State.push_apply]

section Sample
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (z : Ω → Q)

theorem sampled_strict (hm : Measurable (normalized ∘ z)) (hp : 0 < u) (hu : |u| < 1) :
    floorBound u < discrepancy (ν.map (normalized ∘ z)) hu := by
  haveI : IsProbabilityMeasure (ν.map (normalized ∘ z)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply law_strict _ hp hu
  rw [ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const
    (State.measurable_read (surplus hu)))]
  exact Eventually.of_forall fun ω =>
    normalized_strict (z ω) (surplus_nonneg hp hu) 0 (surplus_pos hp hu)

theorem sampled_obstruction (hm : Measurable (normalized ∘ z)) (hp : 0 < u) (hu : |u| < 1) :
    ¬ ∀ i, ν.map (normalized ∘ pushConfig hu (phase i) ∘ z) = ν.map (normalized ∘ z) := by
  haveI : IsProbabilityMeasure (ν.map (normalized ∘ z)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  intro h
  apply no_invariant (ν.map (normalized ∘ z)) hp hu
  intro i
  rw [Measure.map_map (State.measurable_push hu _) hm,← h i]
  have e : State.push hu (phase i) ∘ normalized ∘ z =
      normalized ∘ pushConfig hu (phase i) ∘ z := funext fun ω => (covariance hu _ _).symm
  rw [e]
end Sample

/-- Any measurable structure with the stated measurable observables
and pushforwards suffices. No topology on the configuration space is used. -/
theorem no_metric_law [MeasurableSpace Q] (ν : Measure Q) [IsProbabilityMeasure ν]
    (hm : Measurable normalized) (hp : 0 < u) (hu : |u| < 1)
    (ht : ∀ i, Measurable (pushConfig hu (phase i))) :
    ¬ ∀ i, ν.map (pushConfig hu (phase i)) = ν := by
  intro h
  apply sampled_obstruction ν id hm hp hu
  intro i
  rw [Function.comp_id,Function.comp_id,← Measure.map_map hm (ht i),h]

#print axioms normalized_smeared
#print axioms geometry_strict
#print axioms covariance
#print axioms sampled_strict
#print axioms sampled_obstruction
#print axioms no_metric_law
end ADM.VolumeLaw
