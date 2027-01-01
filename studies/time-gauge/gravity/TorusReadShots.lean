import TorusReadInverse
import ConeReadTrials

/-! # A finite detector protocol and a quantitative time error guarantee -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


open MeasureTheory ProbabilityTheory
open ADM.Cone.Volume.Read
open scoped ENNReal

namespace Ramp
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {E : Fin N → Set Ω} {p s r v : ℝ} {f : ℝ → ℝ} (h : Ramp f s r v)

/-- The decoder is calibrated on f. The actual success probability can
differ by b, for example due to a finite spatial cutoff. -/
theorem risk {t b ε : ℝ} (ht : t ∈ window s r) (hb : |f t - p| ≤ b)
    (he : 0 < ε) (hN : 0 < N) (hp : Trials.Bernoulli μ E p) :
    μ.real {ω | (b+ε)/(|v|/2) < |t - h.decode (Trials.average E ω)|} ≤
      1 / (4 * (N:ℝ) * ε^2) := by
  refine (measureReal_mono ?_).trans (hp.error_bound hN he)
  intro ω hω
  change ε < |p - Trials.average E ω|
  by_contra! hn
  exact (not_lt_of_ge ((h.decode_error ht).trans
    (div_le_div_of_nonneg_right ((abs_sub_le _ p _).trans (add_le_add hb hn))
      (by positivity)))) hω

end Ramp

/-- Reprepare the same input N times and project on the same ket each time. -/
def bit (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1-p) • Measure.dirac false

theorem bit_probability {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (bit p) := by
  constructor
  simp only [bit,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),add_sub_cancel,ENNReal.ofReal_one]

theorem bit_hit {p : ℝ} (h : 0 ≤ p) : (bit p).real {true} = p := by
  simp [Measure.real_def,bit,ENNReal.toReal_ofReal h]

abbrev Data (N : ℕ) := Fin N → Bool

def sample (p : ℝ) (N : ℕ) : Measure (Data N) := Measure.pi (fun _ : Fin N => bit p)

def success {N : ℕ} (i : Fin N) : Set (Data N) := {ω | ω i = true}

theorem success_measurable {N : ℕ} (i : Fin N) : MeasurableSet (success i) :=
  (measurable_pi_apply i : Measurable (fun ω : Data N => ω i)) (measurableSet_singleton true)

def frequency {N : ℕ} : Data N → ℝ := Trials.average success

theorem frequency_measurable {N : ℕ} : Measurable (frequency (N:=N)) :=
  Trials.average_measurable success_measurable

theorem sample_probability {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (N : ℕ) :
    IsProbabilityMeasure (sample p N) := by
  letI := bit_probability hp
  unfold sample
  infer_instance

theorem repetitions {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (N : ℕ) :
    Trials.Bernoulli (sample p N) success p := by
  letI := bit_probability hp
  have he (i : Fin N) : sample p N (success i) = bit p {true} :=
    (measurePreserving_eval (fun _ : Fin N => bit p) i).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet
  have hm (i : Fin N) : (sample p N).real (success i) = p := by
    rw [measureReal_def,he]
    exact bit_hit hp.1
  refine ⟨success_measurable,hm,fun i j hij => ?_⟩
  have h : iIndepFun (fun i : Fin N => fun ω : Data N => ω i) (sample p N) :=
    iIndepFun_pi (X:=fun _ : Fin N => @id Bool) (μ:=fun _ => bit p)
      (fun _ => measurable_id.aemeasurable)
  have h' : sample p N (success i ∩ success j) = sample p N (success i) * sample p N (success j) :=
    (h.indepFun hij).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton true) (measurableSet_singleton true)
  rw [measureReal_def,h',ENNReal.toReal_mul,← measureReal_def,← measureReal_def,hm,hm,sq]

theorem Ramp.shots {f : ℝ → ℝ} {s r v : ℝ} (h : Ramp f s r v)
    {N : ℕ} {p t b ε : ℝ} (ht : t ∈ window s r) (hp : p ∈ Icc (0:ℝ) 1)
    (hb : |f t - p| ≤ b) (he : 0 < ε) (hN : 0 < N) :
    (sample p N).real {ω | (b+ε)/(|v|/2) < |t - h.decode (frequency ω)|} ≤
      1 / (4 * (N:ℝ) * ε^2) := by
  letI := sample_probability hp N
  exact h.risk ht hb he hN (repetitions hp N)

#print axioms Ramp.risk
#print axioms repetitions
#print axioms Ramp.shots

end ADM.Quantum.TorusRead
