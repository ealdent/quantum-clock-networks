import SliceSelectorCost
import SliceLocalFormTimes

/-! # Same resolution at both times and the exact divergence of the RMS budget -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap Filter LocalForm
variable {δ : ℝ}

/-- No time dependence is imposed on the operator family.
The same positive width is used at both times. -/
def W (G : ℝ → Op E) (r δ : ℝ) (x : X) (v : E) : H E :=
  A δ x (G r) (J E v)

theorem output_orthogonal {x y : X} (hs : δ < chord x y)
    (G K : Op E) (v w : E) :
    ⟪A δ x G (J E v),A δ y K (J E w)⟫_ℂ = 0 := by
  rw [← adjoint_inner_right (A δ x G),A_adjoint,← mul_apply,disjoint hs,
    zero_apply,inner_zero_right]

theorem match_pair (hd : 0 < δ) (hu : δ ≤ 1) (G : ℝ → Op E) (r t : ℝ) (v : E) :
    Match (J E) (T E) (fun x => W G r δ x v) (W G t δ 0 v) (G r v) (G t v) 1 δ 0 0 := by
  apply Match.of_exact
  · intro a x
    exact moves δ (G r) a x v
  · intro x hx
    rw [one_mul] at hx
    unfold W
    rw [output_orthogonal hx,output_orthogonal (chord_symm x 0 ▸ hx)]
  · exact congrArg (fun R : Op E => R v) (A_compress hd hu 0 (G r))
  · exact congrArg (fun R : Op E => R v) (A_compress hd hu 0 (G t))

theorem local_on (G : ℝ → Op E) (S : Set ℝ) (v : E) :
    LocalOn (J E) (T E) G (W G) 1 0 0 S v := by
  intro r _
  filter_upwards [self_mem_nhdsWithin,
    (Metric.ball_mem_nhds r zero_lt_one : Metric.ball r 1 ∈ 𝓝 r) |> mem_nhdsWithin_of_mem_nhds]
    with t ht hu _
  exact match_pair (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from ht)))
    (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hu)) G r t v

theorem scaled_sq (hd : 0 < δ) (hu : δ ≤ 1) (G : ℝ → Op E) (t : ℝ) (x : X) (v : E) :
    δ * (δ * ‖W G t δ x v‖)^2 = π^3 * ‖G t v‖^2 := by
  rw [W,mul_pow,output_sq hd hu,price]
  field_simp

theorem budget_iff (G : ℝ → Op E) (t : ℝ) (v : E) (K : ℝ) (hk : 0 ≤ K) :
    Budget (W G) K v t ↔ G t v = 0 := by
  constructor
  · intro hb
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, π^3 * ‖G t v‖^2 ≤ δ * K^2 := by
      filter_upwards [hb,self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with δ h hd hu
      have hd' : 0 < δ := hd
      rw [← scaled_sq hd' (le_of_lt hu) G t 0 v]
      gcongr
    have hh := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0) (a:=0))).mul_const (K^2)) hp
    rw [zero_mul] at hh
    by_contra h
    exact hh.not_gt (by have := norm_pos_iff.mpr h; positivity)
  · intro hz
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with δ hd hu
    rw [W,output (show 0 < δ from hd) (le_of_lt hu),hz,norm_zero,mul_zero,mul_zero]
    exact hk

#print axioms local_on
#print axioms scaled_sq
#print axioms budget_iff
end ADM.Slice.Selector
