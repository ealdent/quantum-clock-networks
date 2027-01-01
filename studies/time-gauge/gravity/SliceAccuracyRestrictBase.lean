import SliceConePositiveBase

/-! # Ordered weighted-product error on a finite set of frames -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The discrepancy on a subset always uses the same operator family
in all three factors, with the order of the two factors retained. -/
def err (S : Finset ι) (P : ι → Op E) (u v w : ι → ℝ) : Op E :=
  weighted S P u * weighted S P v - weighted S P w

#print axioms err
end ADM.Slice.Accuracy
