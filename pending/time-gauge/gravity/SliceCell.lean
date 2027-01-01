import SliceCellEvent

/-! # The finite physical POVM obtained by Hardy compression

The full event is a projection. Its compression is an effect whose expectation
is the squared norm of the full projection applied to the embedded state.
-/
noncomputable section
namespace ADM.Slice.Cell
open Filter Set MeasureTheory Pair Shift
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

open Hardy (embed Space)
variable {tag : ℝ → ι}

theorem sum_compress [Fintype ι] (tag : ℝ → ι) (hm : Measurable tag) :
    ∑ i, compress embed (proj tag hm i) = 1 := by
  rw [← map_sum,sum_proj]
  change (embed.toContinuousLinearMap†) ∘L ((1 : Op H) ∘L embed.toContinuousLinearMap) = 1
  rw [show (1 : Op H) ∘L embed.toContinuousLinearMap = embed.toContinuousLinearMap from rfl]
  exact embed.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp embed.norm_map

theorem compress_event (hm : Measurable tag) (s : Finset ι) :
    compress embed (event hm s) = ∑ i ∈ s, compress embed (proj tag hm i) :=
  map_sum _ _ _

theorem event_pairing (hm : Measurable tag) (s : Finset ι) (x : H) :
    (⟪x,event hm s x⟫_ℂ).re = ‖event hm s x‖^2 := by
  have hs : ⟪event hm s x,event hm s x⟫_ℂ = ⟪x,event hm s (event hm s x)⟫_ℂ :=
    (event_self hm s).isSymmetric x _
  rw [← ContinuousLinearMap.mul_apply,event_idem] at hs
  rw [← hs]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem event_bounds (hm : Measurable tag) (s : Finset ι) (x : H) :
    (⟪x,event hm s x⟫_ℂ).re ∈ Icc (0:ℝ) (‖x‖^2) := by
  rw [event_pairing]
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  exact ((event hm s).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (event_norm hm s))

theorem compress_pairing (hm : Measurable tag) (s : Finset ι) (x : Space) :
    (⟪x,compress embed (event hm s) x⟫_ℂ).re = ‖event hm s (embed x)‖^2 := by
  rw [compress_apply,ContinuousLinearMap.adjoint_inner_right]
  exact event_pairing hm s (embed x)

theorem compress_bounds (hm : Measurable tag) (s : Finset ι) (x : Space) :
    (⟪x,compress embed (event hm s) x⟫_ℂ).re ∈ Icc (0:ℝ) (‖x‖^2) := by
  rw [compress_pairing,← event_pairing]
  simpa only [embed.norm_map] using event_bounds hm s (embed x)

theorem compress_self (hm : Measurable tag) (s : Finset ι) :
    IsSelfAdjoint (compress embed (event hm s)) :=
  compress_selfAdjoint embed (event_self hm s)

theorem effect_self (tag : ℝ → ι) (hm : Measurable tag) (i : ι) :
    IsSelfAdjoint (compress embed (proj tag hm i)) :=
  compress_selfAdjoint embed (proj_self tag hm i)

theorem effect_bounds (tag : ℝ → ι) (hm : Measurable tag) (i : ι) (x : Space) :
    (⟪x,compress embed (proj tag hm i) x⟫_ℂ).re ∈ Icc (0:ℝ) (‖x‖^2) := by
  rw [← event_singleton hm i]
  exact compress_bounds hm _ x

#print axioms sum_compress
#print axioms compress_event
#print axioms event_pairing
#print axioms event_bounds
#print axioms compress_pairing
#print axioms compress_bounds
#print axioms compress_self
#print axioms effect_self
#print axioms effect_bounds
end ADM.Slice.Cell
