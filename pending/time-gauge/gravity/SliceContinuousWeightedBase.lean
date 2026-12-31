import SliceContinuousMeter

/-! # Centered weighted second moments of a continuous readout -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

namespace Readout
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

/-- Weight h between the two copies of the centered reading f. -/
def weighted (f h : C(Ω,ℝ)) : Op E :=
  D.avg (f*h*f) - D.avg f * D.avg (h*f) - D.avg (f*h) * D.avg f +
    D.avg f * D.avg h * D.avg f

theorem weighted_one (f : C(Ω,ℝ)) : D.weighted f 1 = D.defect f f := by
  rw [weighted,defect,mul_one,one_mul,D.one,mul_one,sub_add_cancel]

theorem weighted_self (f h : C(Ω,ℝ)) : IsSelfAdjoint (D.weighted f h) := by
  rw [IsSelfAdjoint,weighted,star_add,star_sub,star_sub,star_mul,star_mul,star_mul,star_mul]
  simp only [(D.self _).star_eq,mul_comm h f,mul_assoc]
  abel

#print axioms weighted
#print axioms weighted_one
#print axioms weighted_self

end Readout
end ADM.Slice.ContinuousMeter
