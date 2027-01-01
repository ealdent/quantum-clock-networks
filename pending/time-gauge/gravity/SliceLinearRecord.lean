import SliceAccuracyDirection
import SliceConeReflect

/-! # Recover a nonnegative coefficient using one return channel -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}

/-- The coefficient visible on a return to outcome i through j. -/
def pairSum (x : Row ι) (i j : ι) := x (i,j) + x (j,i)

/-- Record only the symmetrized entries through i in a subset of labels. -/
def record (B : Submodule ℝ (Row ι)) (i : ι) (S : Finset ι) : Submodule ℝ (Row ι) where
  carrier := {x | ∃ y ∈ B, ∀ j ∈ S, pairSum y i j = pairSum x i j}
  zero_mem' := ⟨0,B.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    refine ⟨u+v,B.add_mem hu hv,fun j hj => ?_⟩
    have e := eu j hj
    have f := ev j hj
    simp only [pairSum,Pi.add_apply] at e f ⊢
    linarith
  smul_mem' := by
    rintro c x ⟨u,hu,eu⟩
    refine ⟨c • u,B.smul_mem c hu,fun j hj => ?_⟩
    simp only [pairSum,Pi.smul_apply,smul_eq_mul,← mul_add]
    exact congrArg (c * ·) (eu j hj)

def FlatAt (B : Submodule ℝ (Row ι)) (i : ι) (S : Finset ι) : Prop :=
  ∀ y ∈ B, (∀ j ∈ S, 0 ≤ pairSum y i j) → ∀ j ∈ S, pairSum y i j = 0

theorem LocalControl.record (h : LocalControl B Finset.univ r a b)
    (i : ι) (S : Finset ι) (hi : i ∈ S) :
    LocalControl (Accuracy.record B i S) S r a b := by
  filter_upwards [h] with t ht
  refine ⟨_,ht,fun j hj => ?_⟩
  simp only [pairSum,lawRow,coeff,masked_mem _ hi,masked_mem _ hj,masked_mem _ (Finset.mem_univ _)]

omit [Fintype ι] in
theorem FlatAt.spread (h : FlatAt B i S) (hi : i ∈ S) (hj : j ∈ S)
    (he : spreadRow S r ∈ record B i S) : r i = r j := by
  obtain ⟨y,hy,eq⟩ := he
  have hv (l : ι) (hl : l ∈ S) : pairSum (-y) i l = (r i - r l)^2 := by
    have e := eq l hl
    simp only [pairSum,spreadRow,coeff,masked_mem _ hi,masked_mem _ hl,Pi.neg_apply] at e ⊢
    linarith
  have hz := h _ (B.neg_mem hy) (fun l hl => (hv l hl).symm ▸ sq_nonneg _) _ hj
  rw [hv _ hj] at hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
#print axioms LocalControl.record
#print axioms FlatAt.spread

end Accuracy

end ADM.Slice
