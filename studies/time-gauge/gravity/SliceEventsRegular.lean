import SliceEventsRegularTorus
import SliceContinuousWeightedProduct

/-! # Weakly continuous event readings at arbitrary and horizontal jets -/
noncomputable section
namespace ADM.Slice.Events
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt periodic)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E}

open LocalAction.Torus (EU Periodic Deck spatial)
variable {δ : Deck} {t : ℝ}

/-- Contractivity of *each* readout lets us change a continuous symbol through
its base value without assuming continuity of the readout family. -/
theorem change_symbol {I : Type} [TopologicalSpace I] {p : I} {d : I → Readout Ω E}
    {v w : E} {f g : I → C(Ω,ℝ)} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (he : f p = g p)
    (hc : ContinuousAt (fun y => ⟪w,(d y).avg (f y) v⟫_ℂ) p) :
    ContinuousAt (fun y => ⟪w,(d y).avg (g y) v⟫_ℂ) p := by
  have ht : Tendsto (fun y => (d y).avg (g y - f y)) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm (fun y => (d y).avg_norm (g y - f y)) ?_
    simpa only [he,sub_self,norm_zero] using (hg.sub hf).norm.tendsto
  have hm : Tendsto (fun y => ⟪w,(d y).avg (g y - f y) v⟫_ℂ) (𝓝 p) (𝓝 0) := by
    have hh : Continuous (fun L : Op E => ⟪w,L v⟫_ℂ) := by fun_prop
    simpa only [Function.comp_def,ContinuousLinearMap.zero_apply,inner_zero_right] using
      (hh.tendsto 0).comp ht
  simpa only [map_sub,ContinuousLinearMap.sub_apply,inner_sub_right,
    add_sub_cancel,he,add_zero] using hc.tendsto.add hm

/-- The event and its spatial tangent may vary jointly. -/
theorem weak_joint (H : SmoothFamily F) {z : Jet} (hz : z ∈ Multi.common F)
    {μ : V →L[ℝ] ℝ} {v w : E}
    (hc : ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,z.2)) v⟫_ℂ) z.1) :
    ContinuousAt (fun j : Jet => ⟪w,(D j.1).avg (N F μ j) v⟫_ℂ) z := by
  have hn := (H.fderiv_N μ hz).continuousAt
  have hf : ContinuousAt (fun j : Jet => N F μ (j.1,z.2)) z :=
    hn.comp (f:=fun j : Jet => (j.1,z.2)) (continuousAt_fst.prodMk_nhds continuousAt_const)
  exact change_symbol (d:=fun j : Jet => D j.1) hf hn rfl (hc.comp continuousAt_fst)

/-- In particular the symbol may be frozen while the event varies. -/
theorem weak_frozen (H : SmoothFamily F) {z : Jet} (hz : z ∈ Multi.common F)
    {μ : V →L[ℝ] ℝ} {v w : E}
    (hc : ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,z.2)) v⟫_ℂ) z.1) :
    ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ z) v⟫_ℂ) z.1 := by
  have hf : ContinuousAt (fun p : V => N F μ (p,z.2)) z.1 :=
    (H.fderiv_N μ hz).continuousAt.comp (f:=fun p : V => (p,z.2))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  exact change_symbol hf continuousAt_const rfl hc

theorem Marks.weak_horizontal (r : Marks (EU F spatial) F D h) (H : SmoothFamily F)
    (hper : Periodic F spatial) (hh : h ≠ 0) (hr : r.Weak)
    (ha : horizontal t ∈ EU F spatial) (x : X) :
    ∀ᶠ L in 𝓝 (fderiv ℝ (horizontal t) x), ∀ (μ : V →L[ℝ] ℝ) (v w : E),
      ContinuousAt (fun y : X => ⟪w,(D (t,y)).avg (N F μ ((t,y),L)) v⟫_ℂ) x := by
  filter_upwards [r.weak_EU H hper hh hr ha x] with L hL μ v w
  exact (hL μ v w).comp (f:=horizontal t) (horizontal_smooth t).continuous.continuousAt

theorem Marks.weak_horizontal_U (r : Marks (LocalAction.Torus.U F spatial) F D h)
    (H : SmoothFamily F) (hper : Periodic F spatial) (hh : h ≠ 0) (hr : r.Weak)
    (ha : horizontal t ∈ LocalAction.Torus.U F spatial) (x : X) :
    ∀ᶠ L in 𝓝 (fderiv ℝ (horizontal t) x), ∀ (μ : V →L[ℝ] ℝ) (v w : E),
      ContinuousAt (fun y : X => ⟪w,(D (t,y)).avg (N F μ ((t,y),L)) v⟫_ℂ) x := by
  filter_upwards [r.weak_U H hper hh hr ha x] with L hL μ v w
  exact (hL μ v w).comp (f:=horizontal t) (horizontal_smooth t).continuous.continuousAt

#print axioms change_symbol
#print axioms weak_joint
#print axioms weak_frozen
#print axioms Marks.weak_horizontal
#print axioms Marks.weak_horizontal_U
end ADM.Slice.Events
