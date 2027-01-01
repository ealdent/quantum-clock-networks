import GowdyStatCalibration
import ConeReadTrials

/-! # Repeating the paired scaled-position measurement

One draw is an entire paired tower. At each tested mode we keep a single
bit per draw. The independence used below is between draws.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000

open ADM.Cone.Volume.Read

abbrev Data (N : ℕ) := Fin N → Paired

def draws (s t : ℝ) (N : ℕ) : Measure (Data N) :=
  Measure.pi (fun _ : Fin N => bothY s t)

instance draws_probability (s t : ℝ) (N : ℕ) : IsProbabilityMeasure (draws s t N) := by
  letI := bothY_probability s t
  unfold draws
  infer_instance

variable {s t : ℝ} {N : ℕ}

def events (n : ℕ) (i : Fin N) : Set (Data N) := {ω | ω i ∈ hit n}

theorem events_measurable (n : ℕ) (i : Fin N) : MeasurableSet (events n i) :=
  (measurable_pi_apply i) (hit_measurable n)

/-- Exact marginals and pairwise independence for the empirical hit frequencies. -/
theorem trials (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    Trials.Bernoulli (draws s t N) (events n) (signal s t n) := by
  letI := bothY_probability s t
  have he (i : Fin N) : (draws s t N) (events n i) = (bothY s t) (hit n) :=
    (measurePreserving_eval (fun _ : Fin N => bothY s t) i).measure_preimage
      (hit_measurable n).nullMeasurableSet
  have hm (i : Fin N) : (draws s t N).real (events n i) = signal s t n := by
    rw [measureReal_def,he]
    exact hit_probability hs ht n
  refine ⟨events_measurable n,hm,fun i j hij => ?_⟩
  have h : iIndepFun (fun i : Fin N => fun ω : Data N => ω i) (draws s t N) :=
    iIndepFun_pi (X := fun _ : Fin N => @id Paired) (μ := fun _ => bothY s t)
      (fun _ => measurable_id.aemeasurable)
  have h' : draws s t N (events n i ∩ events n j) =
      draws s t N (events n i) * draws s t N (events n j) :=
    (h.indepFun hij).measure_inter_preimage_eq_mul _ _ (hit_measurable n) (hit_measurable n)
  rw [measureReal_def,h',ENNReal.toReal_mul,← measureReal_def,← measureReal_def,hm,hm,sq]

/-- A finite count vector, using the rational squared-radius cuts 1/(n+1). -/
def Test.observe (T : Test) (ω : Data N) : T.Counts N := fun n =>
  ⟨(Finset.univ.filter fun i => ((1 / ((n.val:ℚ)+1):ℚ):ℝ) < (radii (ω i) n.val)^2).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ
        (fun i => ((1 / ((n.val:ℚ)+1):ℚ):ℝ) < (radii (ω i) n.val)^2))⟩

theorem Test.count_eq (T : Test) (ω : Data N) (n : T.modes) :
    Trials.average (events n.val) ω = ((T.observe ω n).val:ℝ) / (N:ℝ) := by
  unfold Trials.average Trials.hit events observe
  simp only [Set.indicator,Set.mem_setOf_eq,hit_iff,Pi.one_apply,Finset.sum_boole]

theorem Test.observe_depends (T : Test) (ω ω' : Data N)
    (h : ∀ i (n : T.modes), radii (ω i) n.val = radii (ω' i) n.val) :
    T.observe ω = T.observe ω' := by
  funext n
  apply Fin.ext
  simp only [observe, h _ n]

theorem Test.observe_invariant (T : Test) (θ : Fin N → Tower) (ω : Data N) :
    T.observe (fun i => turn (θ i) (ω i)) = T.observe ω :=
  T.observe_depends _ _ fun i n => congrFun (radii_invariant (θ i) (ω i)) n.val

theorem Test.observe_measurable (T : Test) (N : ℕ) : Measurable (T.observe (N := N)) := by
  refine measurable_pi_lambda _ fun n => ?_
  have hm : Measurable fun ω : Data N => (T.observe ω n).val := by
    have h : Measurable fun ω : Data N =>
        ∑ i : Fin N, (events n.val i).indicator (1 : Data N → ℕ) ω :=
      Finset.measurable_sum _ fun i _ => measurable_one.indicator (events_measurable _ i)
    simpa only [Set.indicator,events,Set.mem_setOf_eq,hit_iff,Pi.one_apply,Finset.sum_boole,
      Nat.cast_id,observe] using h
  refine measurable_to_countable' fun j => ?_
  have he : (fun ω : Data N => T.observe ω n) ⁻¹' {j} =
      (fun ω : Data N => (T.observe ω n).val) ⁻¹' {j.val} := by
    ext ω
    simp [Fin.val_inj]
  rw [he]
  exact hm (measurableSet_singleton _)

#print axioms draws_probability
#print axioms trials
#print axioms Test.count_eq
#print axioms Test.observe_depends
#print axioms Test.observe_invariant
#print axioms Test.observe_measurable
end ADM.Gowdy.UV.Stat
