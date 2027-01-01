import TorusBoundaryClock

/-! # Counting independent yes or no measurements across the finite family -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open MeasureTheory ProbabilityTheory
open TorusRead (Data sample frequency sample_probability repetitions)
open TorusTomography (Probe table decode)
variable {ι : Type} [Fintype ι]

def law (p : ι → ℝ) (N : ℕ) : Measure (ι → Data N) :=
  Measure.pi (fun i => sample (p i) N)

def observed {N : ℕ} (w : ι → Data N) : ι → ℝ := fun i => frequency (w i)

theorem law_probability {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (N : ℕ) :
    IsProbabilityMeasure (law p N) := by
  letI : ∀ i, IsProbabilityMeasure (sample (p i) N) := fun i => sample_probability (hp i) N
  unfold law
  infer_instance

theorem sampling {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (he : 0 < ε) :
    (law p N).real {w | ε < ‖observed w - p‖} ≤
      (Fintype.card ι : ℝ)/(4 * (N:ℝ) * ε^2) := by
  letI : ∀ i, IsProbabilityMeasure (sample (p i) N) := fun i => sample_probability (hp i) N
  letI := law_probability hp N
  let B := fun i => {w : Data N | ε < |p i - frequency w|}
  let bad := fun i => {w : ι → Data N | w i ∈ B i}
  have hm (i : ι) : (law p N).real (bad i) ≤ 1 / (4 * (N:ℝ) * ε^2) := by
    have h : law p N (bad i) = sample (p i) N (B i) :=
      (measurePreserving_eval (fun j => sample (p j) N) i).measure_preimage
        (Set.to_countable (B i)).measurableSet.nullMeasurableSet
    rw [measureReal_def,h,← measureReal_def]
    exact (repetitions (hp i) N).error_bound hN he
  have hs : {w : ι → Data N | ε < ‖observed w - p‖} ⊆ ⋃ i ∈ Finset.univ, bad i := by
    intro w hw
    by_contra h
    refine (not_le.mpr hw) ((pi_norm_le_iff_of_nonneg he.le).mpr ?_)
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
    exact not_lt.mp fun hh => h (mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hh⟩)
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ bad).trans ?_)
  calc
    _ ≤ ∑ _i : ι, 1 / (4 * (N:ℝ) * ε^2) := Finset.sum_le_sum fun i _ => hm i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_div_assoc,mul_one]

#print axioms law_probability
#print axioms sampling

end ADM.Quantum.TorusAtlas.Clip.Boundary
