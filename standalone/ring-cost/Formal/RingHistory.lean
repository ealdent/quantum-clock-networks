import Formal.RingRecord
import Formal.RingPorts

/-!
Converse check on the history-law model. Every finite physical
experiment has a law of hidden phases and visible final reports with
the prescribed score. The finite observation can be held forever.
-/
noncomputable section
namespace RingHistory
open RingHaar RingRecord RingObservation RingMemory RingPorts RingRun RingGram
open RingForest RingEncoding RingStation RingGraph RingPadding RingLaboratory
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

abbrev Sample (E : Type) := (E → Circle) × (E → Circle)

def visible (E : Type) : View (Sample E) :=
  ⟨MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace (E → Circle))⟩

variable {E K J L : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype J] [Fintype L] [DecidableEq L]
    {e : Basis E J K} {R : RingHaar.Ring E}
    {M : Lab E K} {B : E → Mat K} {x : E → ℝ}

def out (w : Sample E) : Report E := ⟨fun i => ↑(w.2 i),fun _ => Circle.norm_coe _⟩
def point (U : Report E) (z : E → Circle) : Sample E :=
  (z,fun i => ⟨U.value i,mem_sphere_zero_iff_norm.mpr (U.unit i)⟩)

omit [DecidableEq E] [Fintype E] in
theorem reads_out : reads (visible E) out := by
  have h : Measurable[(visible E).sets] (Prod.snd : Sample E → (E → Circle)) :=
    measurable_iff_comap_le.mpr le_rfl
  have c : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
  exact fun i => c.measurable.comp ((measurable_pi_apply i).comp h)

omit [DecidableEq E] in
theorem fixed (U : Report E) (ν : Measure (E → Circle)) :
    OneRecord (visible E) (ν.map (point U)) (point U 1) := by
  have hp : Measurable (point U) := measurable_id.prodMk measurable_const
  have hs : ∀ᵐ w ∂ν.map (point U), w.2 = (point U 1).2 := by
    rw [ae_map_iff hp.aemeasurable ((isClosed_eq continuous_snd continuous_const).measurableSet)]
    exact Filter.Eventually.of_forall fun _ => rfl
  intro s h
  obtain ⟨t,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp h
  exact hs.mono fun w eq => by simp only [Set.mem_preimage,eq]

omit [DecidableEq K] in
theorem last (e : Basis E J K) (R : RingHaar.Ring E) (A : Lab E K) (U : Report E) :
    ∃ μ : Measure (Sample E), IsFiniteMeasure μ ∧ Prefix e R Prod.fst (visible E) A μ ∧
      score R Prod.fst μ out = RingBorn.pay e R (effects A) U := by
  let d := chance R e (effects A)
  let ν := (prior E).withDensity (fun z => ENNReal.ofReal (d z))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (RingMass.smooth e R _).2
  let μ := ν.map (point U)
  have hp : Measurable (point U) := measurable_id.prodMk measurable_const
  have law : Marginal e R Prod.fst μ A := by
    intro f hf
    have m : Measurable (fun w : Sample E => f w.1) := hf.measurable.comp measurable_fst
    rw [integral_map hp.aemeasurable m.aestronglyMeasurable]
    have md : AEMeasurable d (prior E) := (RingMass.smooth e R _).1.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ md.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [ENNReal.toReal_ofReal (show 0 ≤ d z from nonnegative R e (ok A) z)]
      rfl
  have h := fixed U ν
  have u : reads ⟨inferInstance⟩ (out (E := E)) :=
    fun i => (reads_out i).mono (measurable_iff_comap_le.mp measurable_snd) le_rfl
  exact ⟨μ,inferInstance,Prefix.stop _ h law,
    constant h reads_out law (RingRecord.integrable R Prod.fst measurable_fst u)⟩

theorem device (h : RingDevice.Device e R B x) (A : Lab E K) (start : Ready e A B) :
    ∃ μ : Measure (Sample E), IsFiniteMeasure μ ∧ Prefix e R Prod.fst (visible E) A μ ∧
      score R Prod.fst μ out = x := by
  induction h generalizing A with
  | stop C U =>
    have d : RingBorn.pay e R (effects A) U = RingBorn.pay e R (RingDevice.effects C) U := by
      funext j
      simp only [RingBorn.pay,RingBorn.intensity,reduced start]
    rw [← d]
    exact last e R A U
  | @act I _ C y a T complete _ ih =>
    letI : MeasurableSpace I := ⊤
    haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    obtain ⟨F,g⟩ := keep start a T complete
    choose ν fin child val using fun i => ih i _ (g i)
    let κ : Kernel I (Sample E) := ⟨ν,measurable_of_finite _⟩
    let μ := (κ ∘ₖ Kernel.const Unit Measure.count) ()
    haveI : IsFiniteMeasure μ := by
      constructor
      rw [show μ = (κ ∘ₖ Kernel.const Unit Measure.count) () from rfl,
        Kernel.comp_apply' _ _ _ MeasurableSet.univ,Kernel.const_apply,lintegral_count,
        tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ => (fin i).measure_univ_lt_top
    refine ⟨μ,inferInstance,Prefix.act a F κ Set.univ (Filter.Eventually.of_forall fun _ => trivial)
      (fun i _ => child i),?_⟩
    have u : reads ⟨inferInstance⟩ (out (E := E)) :=
      fun i => (reads_out i).mono (measurable_iff_comap_le.mp measurable_snd) le_rfl
    have int : Integrable (sample R Prod.fst out) μ :=
      RingRecord.integrable R _ measurable_fst u
    refine (Kernel.integral_comp int).trans ?_
    change (∫ i, score R Prod.fst (ν i) out ∂Measure.count) = ∑ j, y j
    rw [integral_count]
    exact Finset.sum_congr rfl fun i _ => val i

theorem experiment (R : RingHaar.Ring E) (X : Links E L)
    (h : Experiment R (RingPhysical.state R X) x) :
    ∃ μ : Measure (Sample E), IsProbabilityMeasure μ ∧
      Prefix (basis R X) R Prod.fst (visible E) (labs X) μ ∧ score R Prod.fst μ out = x := by
  obtain ⟨μ,fin,p,s⟩ := device ((reduction R X).mp h) _ (begin_at R X)
  have d := p.prior_law (fresh X) measurable_fst
  have one : (μ.map Prod.fst) Set.univ = (prior E) Set.univ := congrArg (fun m => m Set.univ) d
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at one
  exact ⟨μ,⟨one.trans measure_univ⟩,p,s⟩

end RingHistory
