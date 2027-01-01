import ConeReadTable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The actual product distribution of position outcomes

The normalized squared modulus defines a probability measure for every
nonvanishing compact slice. Its finite products realize the sampling
hypotheses using the coordinate positions themselves. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open KG MeasureTheory Set
set_option maxHeartbeats 950000

def position (f : ℝ → ℂ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (‖f x‖^2 / mass f)

def repetitions (f : ℝ → ℂ) (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => position f

def draws (N : ℕ) (i : Fin N) (ω : Fin N → ℝ) := ω i

variable {f g : ℝ → ℂ} {Ψ : Field} {v κ q V : ℝ}

theorem position_apply (hc : Continuous f) (hs : HasCompactSupport f) (hm : 0 < mass f)
    {S : Set ℝ} (hS : MeasurableSet S) :
    position f S = ENNReal.ofReal ((∫ x in S, ‖f x‖^2) / mass f) := by
  have hi : Integrable (fun x => ‖f x‖^2 / mass f) (volume.restrict S) :=
    ((norm_integrable hc hs).div_const (mass f)).integrableOn
  rw [position, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => div_nonneg (sq_nonneg _) hm.le), integral_div]

theorem position_probability (hc : Continuous f) (hs : HasCompactSupport f) (hm : 0 < mass f) :
    IsProbabilityMeasure (position f) := by
  refine ⟨?_⟩
  rw [position_apply hc hs hm MeasurableSet.univ, setIntegral_univ]
  change ENNReal.ofReal (mass f / mass f) = 1
  rw [div_self hm.ne', ENNReal.ofReal_one]

theorem position_tail (hc : Continuous f) (hs : HasCompactSupport f) (hm : 0 < mass f) (r : ℝ) :
    (position f).real (Ioi r) = tail f r := by
  rw [measureReal_def, position_apply hc hs hm measurableSet_Ioi, ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg fun x => sq_nonneg _) hm.le)]
  rfl

theorem joint_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {N : ℕ} (s : Finset (Fin N)) (r : ℝ) :
    (Measure.pi (fun _ : Fin N => ν)).real {ω | ∀ i ∈ s, r < ω i} =
      (ν.real (Ioi r)) ^ s.card := by
  let S := fun i : Fin N => if i ∈ s then Ioi r else univ
  have he : {ω : Fin N → ℝ | ∀ i ∈ s, r < ω i} = Set.pi univ S := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simpa [S,hi] using h i hi
      · simp [S,hi]
    · intro h i hi
      simpa [S,hi] using h i
  have hs (i : Fin N) : ν (S i) = if i ∈ s then ν (Ioi r) else 1 := by
    by_cases hi : i ∈ s <;> simp [S,hi]
  rw [measureReal_def, he, Measure.pi_pi]
  simp only [hs]
  rw [← Finset.prod_filter]
  simp [measureReal_def]

theorem product_sampling (T : Test) (N : ℕ)
    (hc : Continuous (slice Ψ V)) (hs : HasCompactSupport (slice Ψ V))
    (hm : 0 < mass (slice Ψ V)) :
    IsProbabilityMeasure (repetitions (slice Ψ V) N) ∧
      T.Sampling Ψ V (repetitions (slice Ψ V) N) (draws N) := by
  letI := position_probability hc hs hm
  refine ⟨by unfold repetitions; infer_instance, fun r _ => ⟨?_,?_,?_⟩⟩
  · intro i
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · intro i
    have h := joint_probability (ν := position (slice Ψ V)) ({i} : Finset (Fin N)) r
    simpa [repetitions, position_tail hc hs hm, above, draws] using h
  · intro i j hij
    have h := joint_probability (ν := position (slice Ψ V)) ({i,j} : Finset (Fin N)) r
    rw [show {ω : Fin N → ℝ | ∀ l ∈ ({i,j} : Finset (Fin N)), (r:ℝ) < ω l} =
      above (draws N) r i ∩ above (draws N) r j by ext ω; simp [above,draws]] at h
    simpa [repetitions, position_tail hc hs hm, hij] using h

theorem physical_sampling (hv : 0 < v) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g)
    (hne : g ≠ 0) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V)
    (T : Test) (N : ℕ) :
    IsProbabilityMeasure (repetitions (slice Ψ V) N) ∧
      T.Sampling Ψ V (repetitions (slice Ψ V) N) (draws N) := by
  obtain ⟨hc,hs⟩ := slice_regular hv.ne' hg sg hp hi hV
  exact product_sampling T N hc hs (mass_pos hc hs
    (slice_edge hv.ne' hg (RightEdge.of_compact sg hne) hp hi hV))

#print axioms position_probability
#print axioms position_tail
#print axioms joint_probability
#print axioms product_sampling
#print axioms physical_sampling
end ADM.Cone.Volume.Read
