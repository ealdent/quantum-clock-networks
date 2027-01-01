import SliceLinearPositive
import SliceAccuracyBound

/-! # A return row at the original noise level -/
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

variable {d : Finset (Test F)}

theorem Spans.return_row (hd : Spans d) (i : ι) :
    ∃ x ∈ Controlled (raw '' (↑d : Set (Test F))) 0, (∀ j, x (j,j) = 0) ∧
      ∀ j, Label F i ≠ Label F j → 1 ≤ pairSum x i j := by
  let V := Submodule.span ℝ (raw '' (↑d : Set (Test F)))
  have hdg (y : Row ι) (hy : y ∈ V) (l : ι) : y (l,l) = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T,_,rfl⟩ := hy
      exact raw_diag _ _
    | zero => rfl
    | add _ _ _ _ hx hy => simp only [Pi.add_apply,hx,hy,add_zero]
    | smul _ _ _ hx => simp only [Pi.smul_apply,hx,smul_zero]
  obtain ⟨x,hx,hh⟩ := expose hdg hd (Finset.mem_univ i)
  have hin : V ≤ Controlled (raw '' (↑d : Set (Test F))) 0 :=
    Submodule.span_le.mpr (fun _ ht => sampled ht)
  exact ⟨x,hin hx,hdg x hx,fun j => hh _ (Finset.mem_univ j)⟩
#print axioms Spans.return_row

end Accuracy

end ADM.Slice
