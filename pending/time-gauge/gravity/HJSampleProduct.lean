import HJSampleEvents
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Independent Gaussian coordinates on the countable product space

The scaling map gives a coupling of all the observed laws on one noise space.
No nonzero-variance assumption is needed for individual coordinates.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace ADM.Quantum.HJ.Sample

/-- Independent standard real Gaussians indexed by n = 0, 1, ... -/
def noise : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance noise_probability : IsProbabilityMeasure noise := by
  unfold noise
  infer_instance

theorem noise_eval (n : ℕ) : noise.map (fun y => y n) = gaussianReal 0 1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).map_eq

theorem noise_independent : iIndepFun (fun (n : ℕ) (y : ℕ → ℝ) => y n) noise :=
  iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1) (X := fun _ : ℕ => @id ℝ)
    (fun _ => measurable_id)

/-- Distribution of the entire observed sequence. -/
def law (σ : ℕ → ℝ) : Measure (ℕ → ℝ) := noise.map (scale σ)

instance law_probability (σ : ℕ → ℝ) : IsProbabilityMeasure (law σ) :=
  Measure.isProbabilityMeasure_map (measurable_scale σ).aemeasurable

theorem law_product (σ : ℕ → ℝ) :
    law σ = Measure.infinitePi (fun n => gaussianReal 0 ⟨σ n ^ 2, sq_nonneg _⟩) := by
  let f (n : ℕ) (x : ℝ) := σ n * x
  have hf (n : ℕ) : Measurable (f n) := measurable_id'.const_mul (σ n)
  unfold law noise scale
  rw [Measure.infinitePi_map_pi _ hf]
  congr 1
  funext n
  simp only [f, gaussianReal_map_const_mul, mul_zero, mul_one]

theorem law_eval (σ : ℕ → ℝ) (n : ℕ) :
    (law σ).map (fun y => y n) = gaussianReal 0 ⟨σ n ^ 2, sq_nonneg _⟩ := by
  rw [law_product]
  exact (measurePreserving_eval_infinitePi _ n).map_eq

theorem law_independent (σ : ℕ → ℝ) :
    iIndepFun (fun (n : ℕ) (y : ℕ → ℝ) => y n) (law σ) := by
  rw [law_product]
  exact iIndepFun_infinitePi (X := fun _ : ℕ => @id ℝ) (fun _ => measurable_id)

#print axioms noise_probability
#print axioms noise_eval
#print axioms noise_independent
#print axioms law_probability
#print axioms law_product
#print axioms law_eval
#print axioms law_independent

end ADM.Quantum.HJ.Sample
