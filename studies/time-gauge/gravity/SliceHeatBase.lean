import SliceFormBase

/-! # Gaussian smoothing of a strongly continuous unitary orbit -/
noncomputable section
namespace ADM.Slice.GroupLaw
open MeasureTheory Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The unnormalized heat vector. The real part of z is imaginary time. -/
def heat (U : ℝ → Op E) (x : E) (σ : ℝ) (z : ℂ) : E :=
  ∫ t : ℝ, Complex.exp (-((((t : ℂ) + Complex.I*z) / (σ : ℂ))^2)) • U t x

#print axioms heat
end ADM.Slice.GroupLaw
