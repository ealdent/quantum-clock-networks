import SliceEventsAction
import SliceEventsCommute
import SliceContinuousWeightedProduct

/-! # Weak convergence of the moving event reading -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout N SmoothFamily)
open LocalAction (LawAt)
open LocalAction.Torus (Deck EU Periodic)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {z : Jet} {x : X} {A : Surface} {δ : Deck} {h : ℝ}

/-- Weak continuity only in the spacetime event, at each fixed nearby slope.
No continuity away from the marked event and no common modulus are needed. -/
abbrev SlopeWeak (F : Ω → Frame) (D : V → Readout Ω E) (z : Jet) : Prop :=
  ∀ᶠ L in 𝓝 z.2, ∀ (μ : V →L[ℝ] ℝ) (v w : E),
    ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,L)) v⟫_ℂ) z.1

/-- Along any converging jets the error from freezing the slope is small
in norm, even with completely discontinuous choices of the measuring map. -/
theorem slope_error {ι : Type} {l : Filter ι} {Z : ι → Jet} (H : SmoothFamily F)
    (hz : z ∈ Multi.common F) (ht : Tendsto Z l (𝓝 z)) (D : V → Readout Ω E)
    (μ : V →L[ℝ] ℝ) :
    Tendsto (fun t => (D (Z t).1).avg (N F μ (Z t)) -
      (D (Z t).1).avg (N F μ ((Z t).1,z.2))) l (𝓝 0) := by
  have hc := (H.fderiv_N μ hz).continuousAt.tendsto
  have hs : Tendsto (fun t => ((Z t).1,z.2)) l (𝓝 z) :=
    ((continuous_fst.tendsto z).comp ht).prodMk_nhds tendsto_const_nhds
  have hd : Tendsto (fun t => N F μ (Z t) - N F μ ((Z t).1,z.2)) l (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (hc.comp ht).sub (hc.comp hs)
  refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_)
    (by simpa only [norm_zero] using hd.norm)
  rw [← map_sub]
  exact (D (Z t).1).avg_norm _

/-- Only one fixed limiting slope enters the weak hypothesis. -/
theorem weak_normal {ι : Type} {l : Filter ι} {Z : ι → Jet} (H : SmoothFamily F)
    (hz : z ∈ Multi.common F) (ht : Tendsto Z l (𝓝 z))
    (μ : V →L[ℝ] ℝ) (v w : E)
    (hw : ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,z.2)) v⟫_ℂ) z.1) :
    Tendsto (fun t => ⟪w,(D (Z t).1).avg (N F μ (Z t)) v⟫_ℂ) l
      (𝓝 ⟪w,(D z.1).avg (N F μ z) v⟫_ℂ) := by
  have hd := ((show Continuous (fun T : Op E => T v) by fun_prop).tendsto 0).comp
    (slope_error H hz ht D μ)
  have he := ((tendsto_const_nhds (x:=w)).inner (𝕜:=ℂ) hd).add (hw.tendsto.comp ((continuous_fst.tendsto z).comp ht))
  simpa only [Function.comp_def,ContinuousLinearMap.zero_apply,inner_zero_right,
    zero_add,ContinuousLinearMap.sub_apply,inner_sub_right,sub_add_cancel] using he

/-- Separate weak continuity of left and right multiplication by one
fixed operator. No product of two weak limits is taken. -/
theorem commute_weak {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → Op E} {Y B : Op E}
    (hc : ∀ᶠ t in l, Commute B (X t))
    (hw : ∀ v w : E, Tendsto (fun t => ⟪w,X t v⟫_ℂ) l (𝓝 ⟪w,Y v⟫_ℂ)) :
    Commute B Y := by
  change B * Y = Y * B
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  refine tendsto_nhds_unique_of_eventuallyEq (hw v (ContinuousLinearMap.adjoint B w))
    (hw (B v) w) ?_
  filter_upwards [hc] with t ht
  rw [ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply,ht.eq]
  rfl

#print axioms slope_error
#print axioms weak_normal
#print axioms commute_weak

end ADM.Slice.Events
