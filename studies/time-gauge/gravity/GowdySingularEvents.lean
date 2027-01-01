import GowdySingularLaw

/-! # Vanishing threshold probabilities and an inaccessible endpoint law

The amplitude measurements are projections in the physical sector.
Each strictly positive threshold eventually has arbitrarily small
probability, yet an exactly vanishing amplitude has probability zero
for every state in the representation. -/
noncomputable section
namespace ADM.Gowdy.Singular
open Physical Position₂ Filter MeasureTheory Set
open Weyl (Time)
open scoped Topology ENNReal
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 210000

def above (i : ℕ) (a : ℝ) : Set (ℕ → ℝ) := {r | a < r i}

theorem above_measurable (i : ℕ) (a : ℝ) : MeasurableSet (above i a) :=
  measurableSet_lt measurable_const (measurable_pi_apply i)

theorem event_zero (s : Time) {E : Set (ℕ → ℝ)} (hm : MeasurableSet E)
    (he : ∀ᶠ r in 𝓝 (0 : ℕ → ℝ), r ∉ E) :
    Tendsto (fun t => ‖event hm (state s t)‖^2) atBot (𝓝 0) := by
  let F := E.indicator (1 : (ℕ → ℝ) → ℝ)
  have hf : Measurable F := measurable_const.indicator hm
  have heq : F =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
    he.mono fun _ hr => indicator_of_notMem hr _
  have hc : ContinuousAt F 0 := continuousAt_const.congr_of_eventuallyEq heq
  have hb (r : ℕ → ℝ) : ‖F r‖ ≤ 1 := by
    by_cases hr : r ∈ E <;> simp [F,hr]
  have hp (t : Time) : (∫ r, F r ∂(distribution s t).map amplitudes) =
      ‖event hm (state s t)‖^2 := by
    unfold F
    rw [integral_indicator_one hm,measureReal_def,distribution,
      event_probability hm,ENNReal.toReal_ofReal (sq_nonneg _)]
  have h := amplitude_law_zero s F hf hc hb
  simp_rw [hp,heq.eq_of_nhds] at h
  exact h

theorem threshold_zero (s : Time) (i : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => ‖event (above_measurable i a) (state s t)‖^2) atBot (𝓝 0) := by
  apply event_zero
  have he := (continuous_apply i).tendsto (0 : ℕ → ℝ)
  filter_upwards [he.eventually (gt_mem_nhds ha)] with r hr
  exact not_lt_of_ge (le_of_lt hr)

theorem zero_measurable (i : ℕ) : MeasurableSet {r : ℕ → ℝ | r i = 0} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem no_atom (x : Sector) (i : ℕ) :
    (born (observe x)).map amplitudes {r | r i = 0} = 0 := by
  rw [Measure.map_apply amplitudes_measurable (zero_measurable i)]
  have hbase : base ((fun z : Config => z i) ⁻¹' {(0:ℝ × ℝ)}) = 0 := by
    have hp : MeasurePreserving (fun z : Config => z i) base (born Weyl.vacuum₂) :=
      paired.coordinate i
    rw [← Measure.map_apply hp.measurable (measurableSet_singleton _),hp.map_eq]
    exact paired.vacuum_ac (measure_singleton _)
  have hac : born (observe x) ≪ base := withDensity_absolutelyContinuous _ _
  refine hac (measure_mono_null ?_ hbase)
  intro z hz
  change (z i).1^2 + (z i).2^2 = 0 at hz
  change z i = (0:ℝ × ℝ)
  exact Prod.ext (by change (z i).1 = 0; nlinarith [sq_nonneg (z i).2])
    (by change (z i).2 = 0; nlinarith [sq_nonneg (z i).1])

theorem zero_projection (i : ℕ) (x : fixed) : event (zero_measurable i) x = 0 := by
  have he := no_atom x.val i
  rw [event_probability (zero_measurable i),ENNReal.ofReal_eq_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

theorem dirac_unattainable (x : fixed) :
    (born (observe x.val)).map amplitudes ≠ Measure.dirac 0 := by
  intro he
  have h := no_atom x.val 0
  rw [he,Measure.dirac_apply' _ (zero_measurable 0),indicator_of_mem] at h
  · exact one_ne_zero h
  · rfl

/-- Some threshold from a fixed countable panel has positive probability
in any proposed unit boundary vector, even at one preselected frequency. -/
theorem threshold_detects (i : ℕ) (x : fixed) (hx : ‖x‖ = 1) :
    ∃ n : ℕ, 0 < ‖event (above_measurable i (1/(n+1:ℝ))) x‖^2 := by
  by_contra! hn
  let μ := born (observe x.val)
  have hnorm : ‖observe x.val‖ = 1 := (observe.norm_map _).trans hx
  haveI : IsProbabilityMeasure μ := Position.born_probability _ hnorm
  have hm (n : ℕ) : ∀ᵐ z ∂μ, ¬ 1/(n+1:ℝ) < amplitudes z i := by
    have he := event_probability (above_measurable i (1/(n+1:ℝ))) x
    rw [Measure.map_apply amplitudes_measurable (above_measurable _ _),
      ENNReal.ofReal_of_nonpos (hn n)] at he
    apply ae_iff.mpr
    simp only [not_not]
    exact he
  have hz : ∀ᵐ z ∂μ, amplitudes z i ≠ 0 := by
    have he := no_atom x.val i
    rw [Measure.map_apply amplitudes_measurable (zero_measurable i)] at he
    apply ae_iff.mpr
    simp only [ne_eq,not_not]
    exact he
  obtain ⟨z,hz',hs⟩ := (hz.and (ae_all_iff.mpr hm)).exists
  have hpos : 0 < amplitudes z i := lt_of_le_of_ne
    (by unfold amplitudes Weyl.radius; positivity) (Ne.symm hz')
  obtain ⟨n,hlt⟩ := exists_nat_one_div_lt hpos
  exact hs n hlt

theorem no_threshold_limit (s : Time) (i : ℕ) (x : fixed) (hx : ‖x‖ = 1) :
    ∃ n : ℕ, ¬ Tendsto
      (fun t => ‖event (above_measurable i (1/(n+1:ℝ))) (state s t)‖^2)
      atBot (𝓝 (‖event (above_measurable i (1/(n+1:ℝ))) x‖^2)) := by
  obtain ⟨n,hn⟩ := threshold_detects i x hx
  exact ⟨n,fun h => hn.ne (tendsto_nhds_unique
    (threshold_zero s i (by positivity : 0 < 1/(n+1:ℝ))) h)⟩

#print axioms threshold_detects
#print axioms no_threshold_limit
#print axioms event_zero
#print axioms threshold_zero
#print axioms no_atom
#print axioms zero_projection
#print axioms dirac_unattainable
end ADM.Gowdy.Singular
