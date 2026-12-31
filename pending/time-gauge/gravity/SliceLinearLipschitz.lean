import SliceLinearImprove

/-! # Linear stability of geometric separation on a common spacelike patch -/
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

def Sensitivity (R : Set (Row ι)) (C : ℝ) : Prop :=
  ∀ (D : Device ι) (δ : ℝ), 0 ≤ δ → Fits R D δ →
    ∀ i j, i ≠ j → ‖D.effect i * D.effect j‖ ≤ C * δ

theorem ProductBound.lipschitz (hb : ProductBound R 0) :
    ∃ C : ℝ, 1 ≤ C ∧ Sensitivity R C := by
  obtain ⟨C,_,hC⟩ := bound_pairs (fun i j : ι => i ≠ j) hb
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro D δ hd hf i j hij
  rcases hd.eq_or_lt with he | he
  · subst δ
    rw [← action_pick,exact_control (hb _ _ hij) hf,norm_zero,mul_zero]
  by_cases hu : δ ≤ 1
  · have hc : Fits R D (cost 0 δ) := by simpa only [cost,pow_zero,pow_one] using hf
    exact (hC D δ he hu hc i j hij).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  have hm := effect_norm D.self D.pos D.total
  calc
    _ ≤ ‖D.effect i‖ * ‖D.effect j‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (hm _) (hm _) (norm_nonneg _) zero_le_one
    _ ≤ _ := mul_le_mul (le_max_left _ _) (le_of_not_ge hu) zero_le_one
      (zero_le_one.trans (le_max_left _ _))

variable {d : Finset (Test F)}

theorem Spans.lipschitz (hd : Spans d) (hin : Function.Injective (Label F)) :
    ∃ C : ℝ, 1 ≤ C ∧ Sensitivity (raw '' (↑d : Set (Test F))) C := by
  have hi : Isolates (raw '' (↑d : Set (Test F))) := by
    intro i
    obtain ⟨w,hw,h₀,h₁⟩ := hd.return_row i
    exact ⟨w,hw,h₀,fun j hij => h₁ j (hin.ne hij)⟩
  exact (hi.linear (k:=Fintype.card ι-1) (fun _ _ h => between hd.all (hin.ne h))).lipschitz
#print axioms ProductBound.lipschitz
#print axioms Spans.lipschitz

end Accuracy

end ADM.Slice
