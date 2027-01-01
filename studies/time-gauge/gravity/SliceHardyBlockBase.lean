import SliceHardyCompression

/-! # Entrywise compression and the spatial metric form -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy

open Pair Shift
open scoped BigOperators InnerProduct
variable {ι : Type} [Fintype ι]

/-- The only implication about the real quadratic form needed below. -/
def Definite (A : Matrix ι ι (Op H)) : Prop :=
  ∀ z : ι → H, (∑ i, (⟪z i, ∑ j, A i j (z j)⟫_ℂ).re) = 0 → z = 0

def reduce (A : Matrix ι ι (Op H)) : Matrix ι ι (Op Space) :=
  A.map (compress embed)

omit [Fintype ι] in
theorem reduce_apply (A : Matrix ι ι (Op H)) (i j : ι) :
    reduce A i j = compress embed (A i j) := rfl

#print axioms reduce_apply

end Hardy

end ADM.Slice
