import GowdyRadialEvent
import GowdyStatCriterion
import GowdyIdentification

/-! # A finite repeated reading from a common physical position measurement

The probability distribution for each copy is the spectral measure
of the radius projections on the translation-invariant Hilbert space.
The repetitions are assumed independent at one common, unknown area.
-/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory Set UV UV.Stat Real Position₂
open Weyl (Time)
open scoped ENNReal
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

theorem separates (s : Time) : Separates s := Signal.injective s.property

theorem readable (s : Time) : FiniteReading s ∧ StreamReading s :=
  ⟨(finite_iff s.property).mpr (separates s),(stream_iff s.property).mpr (separates s)⟩

def radiiLaw (s t : Time) :=
  (distribution s t).map (adjusted scaledUnits ∘ amplitudes)

theorem radiiLaw_eq (s t : Time) : radiiLaw s t = scaledRadiusLaw s t := by
  rw [radiiLaw,← radius_eq,← Measure.map_map measurable_radii (convert_measurable _),
    scaled_law]
  rfl

theorem radius_PVM (s t : Time) {B : Set Tower} (hb : MeasurableSet B) :
    (radiiLaw s t).real B = ‖radial scaledUnits hb (state s t)‖^2 := by
  rw [radiiLaw_eq]
  exact scaled_probability s t hb

instance radiiLaw_probability (s t : Time) : IsProbabilityMeasure (radiiLaw s t) :=
  Measure.isProbabilityMeasure_map
    ((adjusted_measurable scaledUnits).comp amplitudes_measurable).aemeasurable

abbrev Profiles (N : ℕ) := Fin N → Tower

def sample (s t : Time) (N : ℕ) : Measure (Profiles N) :=
  Measure.pi (fun _ : Fin N => radiiLaw s t)

def report (N : ℕ) (z : Data N) : Profiles N := fun i => radii (z i)

theorem report_measurable (N : ℕ) : Measurable (report N) :=
  measurable_pi_lambda _ fun i => measurable_radii.comp (measurable_pi_apply i)

theorem sample_eq (s t : Time) (N : ℕ) :
    (draws s t N).map (report N) = sample s t N := by
  letI := bothY_probability s t
  letI : IsProbabilityMeasure ((bothY s t).map radii) :=
    Measure.isProbabilityMeasure_map measurable_radii.aemeasurable
  have hf : ∀ _ : Fin N, AEMeasurable radii (bothY s t) :=
    fun _ => measurable_radii.aemeasurable
  unfold draws report sample
  rw [Measure.pi_map_pi (f := fun _ => radii) hf,radiiLaw_eq]
  rfl

def counts (T : Stat.Test) {N : ℕ} (z : Profiles N) : T.Counts N := fun n =>
  ⟨(Finset.univ.filter fun i => ((1/((n.val:ℚ)+1):ℚ):ℝ) < z i n.val^2).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ
        (fun i => ((1 / ((n.val:ℚ)+1):ℚ):ℝ) < z i n.val^2))⟩

theorem counts_eq (T : Stat.Test) {N : ℕ} (z : Data N) :
    counts T (report N z) = T.observe z := rfl

theorem counts_measurable (T : Stat.Test) (N : ℕ) : Measurable (counts T (N := N)) := by
  refine measurable_pi_lambda _ fun n => ?_
  let A (i : Fin N) := {z : Profiles N | ((1/((n.val:ℚ)+1):ℚ):ℝ) < z i n.val^2}
  have ha (i : Fin N) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const (((measurable_pi_apply n.val).comp
        (measurable_pi_apply i)).pow_const _)
  have hm : Measurable fun z : Profiles N => (counts T z n).val := by
    have h : Measurable fun z : Profiles N => ∑ i : Fin N, (A i).indicator (1 : Profiles N → ℕ) z :=
      Finset.measurable_sum _ fun i _ => measurable_one.indicator (ha i)
    simpa only [Set.indicator,A,Set.mem_setOf_eq,Pi.one_apply,Finset.sum_boole,
      Nat.cast_id,counts] using h
  refine measurable_to_countable' fun j => ?_
  have he : (fun z : Profiles N => counts T z n) ⁻¹' {j} =
      (fun z : Profiles N => (counts T z n).val) ⁻¹' {j.val} := by
    ext z
    simp [Fin.val_inj]
  rw [he]
  exact hm (measurableSet_singleton _)

def missed (T : Stat.Test) {N : ℕ} (D : T.Counts N → ℚ) (t δ : ℝ) : Set (Profiles N) :=
  {z | δ ≤ |log t - (D (counts T z):ℝ)|}

theorem missed_measurable (T : Stat.Test) {N : ℕ} (D : T.Counts N → ℚ) (t δ : ℝ) :
    MeasurableSet (missed T D t δ) :=
  measurableSet_le measurable_const (measurable_const.sub
    ((measurable_of_countable (fun C => (D C:ℝ))).comp (counts_measurable T N))).abs

theorem event_error (s t : Time) (T : Stat.Test) {N : ℕ} (D : T.Counts N → ℚ) (δ : ℝ) :
    (sample s t N).real (missed T D t δ) = (draws s t N).real (T.failure D t δ) := by
  rw [← sample_eq,Measure.real,Measure.map_apply (report_measurable _) (missed_measurable _ _ _ _)]
  rfl

theorem physical_reading (s : Time) {K : Set ℝ} {δ : ℝ}
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) :
    ∃ T : Stat.Test, ∀ N : ℕ, 0 < N → ∃ D : T.Counts N → ℚ, ∀ t : Time, t.val ∈ K →
      (sample s t N).real (missed T D t δ) ≤
        2*T.modes.card*exp (-2*N*(T.tol:ℝ)^2) := by
  obtain ⟨T,hT⟩ := exponential_reading s.property (separates s) hK hk hd
  refine ⟨T,fun N hn => ?_⟩
  obtain ⟨D,hD⟩ := hT N hn
  exact ⟨D,fun t ht => (event_error s t T D δ).trans_le (hD _ ht)⟩

#print axioms readable
#print axioms radius_PVM
#print axioms sample_eq
#print axioms counts_measurable
#print axioms event_error
#print axioms physical_reading
end ADM.Gowdy.Physical
