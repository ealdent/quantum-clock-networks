import SliceHardyBlockPerp

/-! # An inverse relation after compression implies entrywise invariance -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open Pair Shift ContinuousLinearMap
open scoped InnerProduct
variable {ι : Type} [Fintype ι]


variable {A B : Matrix ι ι (Op H)} [DecidableEq ι]

theorem entry_invariant (hA : Definite A) (hs : ∀ i j, (A i j)† = A j i)
    (hab : A * B = 1) (hba : reduce B * reduce A = 1) (i j : ι) (x : Space) :
    A i j (embed x) = embed (compress embed (A i j) x) := by
  have he := congrFun (invariant_block hA hs hab hba (Pi.single j x)) i
  simpa [act,jap,Pi.single_apply,apply_ite,map_zero,reduce_apply] using he

theorem block_leak_zero (hA : Definite A) (hs : ∀ i j, (A i j)† = A j i)
    (hab : A * B = 1) (hba : reduce B * reduce A = 1) (i j : ι) :
    leak embed (A i j) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mpr (entry_invariant hA hs hab hba i j x)

#print axioms entry_invariant
#print axioms block_leak_zero

end Hardy

end ADM.Slice
