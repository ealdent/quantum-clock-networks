import ConeReadTrials
import Mathlib.Probability.Independence.InfinitePi

/-! # A finite frequency test against the fair-bit prediction -/
noncomputable section
namespace ADM.Slice.Pointer.Trial
open ProbabilityTheory MeasureTheory Set ADM.Cone.Volume.Read
set_option maxHeartbeats 800000

/-- A fresh random preparation and fresh ancilla on each trial. -/
abbrev Data (N : ℕ) := Fin N → Bool

def bit (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1-p) • Measure.dirac false

def law (N : ℕ) (p : ℝ) : Measure (Data N) := Measure.pi fun _ => bit p

def recorded (N : ℕ) (i : Fin N) : Set (Data N) := {ω | ω i = true}

def reject (N : ℕ) (D : ℝ) : Set (Data N) :=
  {ω | D/2 < |Trials.average (recorded N) ω - 1/2|}

variable {p D : ℝ} {N : ℕ}

theorem bit_probability (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (bit p) := by
  constructor
  simp [bit,← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

theorem probability (N : ℕ) (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (law N p) := by
  letI := bit_probability hp
  unfold law
  infer_instance

theorem trials (N : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    Trials.Bernoulli (law N p) (recorded N) p := by
  letI := bit_probability hp
  let μ := fun _ : Fin N => bit p
  have he (i : Fin N) : law N p (recorded N i) = bit p {true} :=
    (measurePreserving_eval μ i).measure_preimage (measurableSet_singleton _).nullMeasurableSet
  have hm (i : Fin N) : (law N p).real (recorded N i) = p := by
    rw [measureReal_def,he]
    simp [bit,ENNReal.toReal_ofReal hp.1]
  refine ⟨fun _ => (Set.to_countable _).measurableSet,hm,fun i j hij => ?_⟩
  have h : iIndepFun (fun i : Fin N => fun ω : Data N => ω i) (law N p) :=
    iIndepFun_pi (X := fun _ : Fin N => @id Bool) (μ := μ)
      (fun _ => measurable_id.aemeasurable)
  have h' : law N p (recorded N i ∩ recorded N j) =
      law N p (recorded N i) * law N p (recorded N j) :=
    (h.indepFun hij).measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton _) (measurableSet_singleton _)
  rw [measureReal_def,h',ENNReal.toReal_mul,← measureReal_def,← measureReal_def,hm,hm,sq]

/-- A false alarm under the commuting prediction. -/
theorem false_alarm (hn : 0 < N) (hd : 0 < D) :
    (law N (1/2)).real (reject N D) ≤ 1/((N:ℝ) * D^2) := by
  have hp : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  letI := probability N hp
  have hh := (trials N hp).error_bound hn (half_pos hd)
  simp_rw [abs_sub_comm (1/2:ℝ)] at hh
  exact hh.trans_eq (by congr 1; ring)

/-- A miss whenever the true first-port frequency differs by at least D. -/
theorem miss (hn : 0 < N) (hd : 0 < D) (hp : p ∈ Icc (0:ℝ) 1)
    (he : D ≤ |p - 1/2|) :
    (law N p).real (reject N D)ᶜ ≤ 4/((N:ℝ)*D^2) := by
  letI := probability N hp
  have hsub : (reject N D)ᶜ ⊆ {ω | D/4 < |p - Trials.average (recorded N) ω|} := by
    intro ω hω
    change ¬ D/2 < |Trials.average (recorded N) ω - 1/2| at hω
    change D/4 < _
    linarith only [abs_sub_le p (Trials.average (recorded N) ω) (1/2),le_of_not_gt hω,he,hd]
  refine (measureReal_mono hsub).trans (((trials N hp).error_bound hn
    (show 0 < D/4 by positivity)).trans_eq ?_)
  rw [show 4*(N:ℝ)*(D/4)^2 = ((N:ℝ)*D^2)/4 by ring]
  ring

#print axioms probability
#print axioms trials
#print axioms false_alarm
#print axioms miss
end ADM.Slice.Pointer.Trial
