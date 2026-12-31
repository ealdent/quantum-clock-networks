import SliceConeStep
import SliceEventsReach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A deck-invariant half-chord and adapted periodic coordinates -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

/-- Half the longest of the three unit-circle chords. -/
def chord (x y : X) : ℝ :=
  ‖fun i : Fin 3 => Real.sin ((x i - y i) / 2)‖

theorem chord_nonneg (x y : X) : 0 ≤ chord x y := norm_nonneg _

theorem chord_le_one (x y : X) : chord x y ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => Real.abs_sin_le_one _

theorem chord_gt_iff {x y : X} {b : ℝ} :
    b < chord x y ↔ ∃ i : Fin 3, b < |Real.sin ((x i-y i)/2)| := by
  simp only [chord, ← not_le, pi_norm_le_iff_of_nonempty, Real.norm_eq_abs, not_forall]

theorem chord_pos_iff {x y : X} : 0 < chord x y ↔ SlopeSeparated x y := by
  rw [chord_gt_iff, SlopeSeparated]
  apply exists_congr
  intro i
  rw [Real.abs_sin_half, Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    sub_pos]
  exact (Real.cos_le_one _).lt_iff_ne

theorem chord_lower (x y : X) (i : Fin 3) (hi : |x i - y i| ≤ Real.pi) :
    |x i - y i| / Real.pi ≤ chord x y := by
  have h := Real.mul_abs_le_abs_sin (x := (x i - y i) / 2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  calc
    _ = 2 / Real.pi * (|x i - y i| / 2) := by ring
    _ ≤ _ := h.trans (norm_le_pi_norm (fun j => Real.sin ((x j - y j) / 2)) i)

theorem chord_coord_le (x y : X) (i : Fin 3) :
    |Real.sin ((x i-y i)/2)| ≤ chord x y :=
  norm_le_pi_norm (fun j => Real.sin ((x j - y j) / 2)) i

theorem chord_symm (x y : X) : chord x y = chord y x := by
  have h : (fun i => Real.sin ((x i - y i) / 2)) =
      -(fun i => Real.sin ((y i - x i) / 2)) := by
    funext i
    rw [Pi.neg_apply,← Real.sin_neg]
    congr 1
    ring
  rw [chord,h,norm_neg,chord]

theorem chord_periodic (x : X) : periodic (chord x) := by
  intro i y
  have hc (j : Fin 3) :
      Real.cos (x j - (y + (2 * π) • TorusSpace.axis i) j) = Real.cos (x j-y j) := by
    by_cases h : i=j
    · simp [TorusSpace.axis,h,← sub_sub,Real.cos_sub_two_pi]
    · simp [TorusSpace.axis,h]
  apply le_antisymm
  · rw [chord,pi_norm_le_iff_of_nonneg (chord_nonneg _ _)]
    intro j
    rw [Real.norm_eq_abs,Real.abs_sin_half,hc j,← Real.abs_sin_half]
    exact chord_coord_le _ _ _
  · rw [chord,pi_norm_le_iff_of_nonneg (chord_nonneg _ _)]
    intro j
    rw [Real.norm_eq_abs,Real.abs_sin_half,← hc j,← Real.abs_sin_half]
    exact chord_coord_le _ _ _

/-- Centering the separating sine at the coordinate midpoint gives twice
the half-chord exactly, even if the sites are arbitrarily close. -/
theorem chord_coordinate {x y : X} {b : ℝ} (h : b < chord x y) :
    ∃ (i : Fin 3) (a : ℝ), 2*b < |ConeGraph.coord i a y - ConeGraph.coord i a x| := by
  obtain ⟨i,hi⟩ := chord_gt_iff.mp h
  refine ⟨i,-(x i+y i)/2,?_⟩
  unfold ConeGraph.coord
  rw [show x i + -(x i+y i)/2 = (x i-y i)/2 by ring,
    show y i + -(x i+y i)/2 = -((x i-y i)/2) by ring,Real.sin_neg,
    show -Real.sin ((x i-y i)/2) - Real.sin ((x i-y i)/2) =
      -(2*Real.sin ((x i-y i)/2)) by ring,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

#print axioms chord_pos_iff
#print axioms chord_lower
#print axioms chord_symm
#print axioms chord_periodic
#print axioms chord_coordinate

end ADM.Slice.LocalAction.Torus
