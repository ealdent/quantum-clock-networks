import SliceLinearSharpTests

/-! # Optimal square-root obstruction for any finite list of actual probes -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

variable {ι : Type} [Fintype ι] {F : ι → Frame} {a b c : ι}

/-- The obstruction is already visible when only two fine effects are
compared. The corrected operators only need to be compatible contractions. -/
theorem distance [DecidableEq ι] (hu : 0 < u) (hs : u ≤ 1/2)
    (hbc : b ≠ c) (hdup : Label F b = Label F c) (hdiff : Label F a ≠ Label F b)
    (R : ι → Op (padded a b c hu hs).H) (hr : ‖R a‖ ≤ 1) (hc : Compatible F R) :
    u/8 ≤ max ‖R a - (padded a b c hu hs).effect a‖
      ‖R b - (padded a b c hu hs).effect b‖ := by
  have hab : a ≠ b := fun h => hdiff (congrArg _ h)
  have hac : a ≠ c := fun h => hdiff ((congrArg (Label F) h).trans hdup.symm)
  have hz : R a * R b = 0 := by
    by_contra hn
    exact hdiff (hc _ _ hn)
  rw [padded_a hu hs hab hac,padded_b hu hs hab hbc]
  exact repair_lower hu hs hr hz (le_max_left _ _) (le_max_right _ _)

/-- Every finite test list allows two-dimensional examples at every small
tolerance. They pass on the entire fiber, at every branch and every scale.
No bounded compatible correction beats order square root on all outcomes. -/
theorem square_root (hbc : b ≠ c) (hdup : Label F b = Label F c)
    (hdiff : Label F a ≠ Label F b) (d : Finset (Test F)) :
    ∃ k : ℝ, 0 < k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ D : Device ι, (∀ i₀ h, Accurate d D i₀ h δ) ∧
        2*k*Real.sqrt δ ≤ ‖D.effect a * D.effect b‖ ∧
        ∀ R : ι → Op D.H, ‖R a‖ ≤ 1 → Compatible F R →
          ∃ i, k*Real.sqrt δ ≤ ‖R i - D.effect i‖ := by
  classical
  let C := 4 + ∑ T ∈ d, |amplitude T a b|
  have hC : 4 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) hC
  refine ⟨1 / (8 * Real.sqrt C),by positivity,?_⟩
  intro δ hδ hd
  let u := Real.sqrt (δ/C)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hδ hc)
  have hs : u ≤ 1/2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,
    (div_le_iff₀ hc).mpr (by linarith)⟩)
  have he : 1 / (8 * Real.sqrt C) * Real.sqrt δ = u/8 := by
    unfold u
    rw [Real.sqrt_div hδ.le]
    ring
  have hf : Fits (raw '' (↑d : Set (Test F))) (padded a b c hu hs) δ := by
    rintro _ ⟨T,hT,rfl⟩
    have h : |amplitude T a b| ≤ C := (Finset.single_le_sum
      (f:=fun T => |amplitude T a b|) (fun _ _ => abs_nonneg _) hT).trans
      (le_add_of_nonneg_left (by norm_num))
    exact (test_bound hu hs hdup hdiff T).trans
      ((mul_le_mul_of_nonneg_right h (sq_nonneg u)).trans_eq
        (by unfold u; rw [Real.sq_sqrt (div_pos hδ hc).le,mul_div_cancel₀ _ hc.ne']))
  refine ⟨padded a b c hu hs,hf.accurate,?_,?_⟩
  · have hab : a ≠ b := fun h => hdiff (congrArg _ h)
    have hac : a ≠ c := fun h => hdiff ((congrArg (Label F) h).trans hdup.symm)
    rw [padded_a hu hs hab hac,padded_b hu hs hab hbc,mul_assoc,he]
    exact le_trans (by linarith : 2*(u/8) ≤ u/4) (individual_large hu hs)
  intro R hr hR
  rw [he]
  rcases le_max_iff.mp (distance hu hs hbc hdup hdiff R hr hR) with hx | hx
  · exact ⟨a,hx⟩
  exact ⟨b,hx⟩

#print axioms distance
#print axioms square_root
end ADM.Slice.Accuracy.Duplicate
