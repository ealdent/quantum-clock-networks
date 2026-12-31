import SliceConeTube
import SliceConeStep

/-! # A uniform spacelike graph criterion with two free endpoint slopes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff Real
set_option maxHeartbeats 900000

namespace ConeGraph

/-- Supremum over the six differences in the standard product-of-circles embedding. -/
def gap (x y : X) : ℝ :=
  ‖fun k : Fin 3 => (Real.sin (x k) - Real.sin (y k), Real.cos (x k) - Real.cos (y k))‖

theorem gap_gt_iff {x y : X} {b : ℝ} :
    b < gap x y ↔ ∃ k : Fin 3, b < |Real.sin (x k) - Real.sin (y k)| ∨
      b < |Real.cos (x k) - Real.cos (y k)| := by
  simp only [gap, ← not_le, pi_norm_le_iff_of_nonempty, Prod.norm_def, Real.norm_eq_abs,
    not_forall, max_le_iff, not_and_or]

theorem witness {x y : X} {b : ℝ} (h : b < gap x y) :
    ∃ (k : Fin 3) (a : ℝ), b < |coord k a y - coord k a x| := by
  obtain ⟨k,hk|hk⟩ := gap_gt_iff.mp h
  · rw [abs_sub_comm] at hk
    exact ⟨k,0, by simpa only [coord, add_zero] using hk⟩
  · rw [abs_sub_comm] at hk
    exact ⟨k,π/2, by simpa only [coord, Real.sin_add_pi_div_two] using hk⟩

theorem separated {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : b < gap x y) :
    SlopeSeparated x y := by
  obtain ⟨k,a,hk⟩ := witness h
  exact ⟨k, coord_separates (sub_ne_zero.mp (abs_pos.mp (hb.trans_lt hk)))⟩

/-- The time cone is uniform on a compact set. The independent neighborhood of
the two slopes is allowed to shrink with the selected points and time. -/
theorem compact {f : Frame} {t : ℝ} {K : Set X} (hK : IsCompact K)
    (ht : ∀ z ∈ K, jet (fun w : X => (t,w)) z ∈ f.dom) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : X) (s : ℝ), C * |s-t| < gap x y →
      ∀ᶠ pq in 𝓝 ((0,0) : X × X), ∃ F, SlopeRealizes F x y t s pq.1 pq.2 ∧
        ∀ z ∈ K, jet (slopeGraph F) z ∈ f.dom := by
  obtain ⟨δ,hδ,hdom⟩ := tube hK ht
  refine ⟨(π+2)/δ, by positivity, ?_⟩
  intro x y s h
  obtain ⟨k,a,hk⟩ := witness h
  have hne : coord k a y ≠ coord k a x :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_le_of_lt (by positivity) hk))
  exact perturb hK (coord_separates hne) (bridge_realizes hne t s)
    (hdom _ ((bridge_smooth ..).differentiable (by simp)) (fun z _ => bridge_small hδ hk z))

end ConeGraph

/-- One constant works simultaneously for every pair of lifts in the closed
fundamental box, in both time directions. -/
theorem slopeCone_frame_realizes {f : Frame} {t : ℝ}
    (ht : ∀ z : X, jet (fun w : X => (t,w)) z ∈ f.dom) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ slopeBox, ∀ y ∈ slopeBox, ∀ s : ℝ,
      (∃ k : Fin 3, C * |s-t| < |Real.sin (x k) - Real.sin (y k)| ∨
        C * |s-t| < |Real.cos (x k) - Real.cos (y k)|) →
      ∀ᶠ pq in 𝓝 ((0,0) : X × X), ∃ F, SlopeRealizes F x y t s pq.1 pq.2 ∧
        ∀ z ∈ insert x (insert y slopeBox), jet (slopeGraph F) z ∈ f.dom := by
  obtain ⟨C,hC,H⟩ := ConeGraph.compact (K := slopeBox) isCompact_Icc (fun z _ => ht z)
  refine ⟨C,hC,?_⟩
  intro x hx y hy s h
  rw [insert_eq_of_mem hy, insert_eq_of_mem hx]
  exact H x y s (ConeGraph.gap_gt_iff.mpr h)

#print axioms ConeGraph.gap_gt_iff
#print axioms ConeGraph.separated
#print axioms ConeGraph.compact
#print axioms slopeCone_frame_realizes

end ADM.Slice
