import SliceEventsRegularBase

/-! # Weak continuity of normal readings forced by two regular output sections -/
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

variable (α : Acts U F D x Q P h B 𝒟 K L R)

/-- At a fixed site, only the coordinate output and the constant output need be
weakly continuous under constant shifts of this surface. -/
theorem Acts.weak_event (H : SmoothFamily F) (hh : h ≠ 0) (hp : Pulse x Q P l)
    (ht : ∀ᶠ d in 𝓝 (0 : V), (fun y => A y + d) ∈ U ∧ FitsAt F x (fun y => A y + d))
    (μ : V →L[ℝ] ℝ) (v w : E)
    (hm : ContinuousAt (fun d : V => ⟪w,(K (α.center 0 μ v)).val (fun y => A y + d)⟫_ℂ) 0)
    (hc : ContinuousAt (fun d : V => ⟪w,(K (α.constant v)).val (fun y => A y + d)⟫_ℂ) 0) :
    ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,fderiv ℝ A x)) v⟫_ℂ) (A x) := by
  have hμ : ContinuousAt (fun d : V => (μ (A x + d) : ℂ)) 0 := by fun_prop
  have hs : ContinuousAt (fun d : V =>
      ⟪w,(D (A x + d)).avg (N F μ (A x + d,fderiv ℝ A x)) v⟫_ℂ) 0 := by
    refine (continuousAt_const (y:=(-Complex.I * (h:ℂ))⁻¹) |>.mul (hm.sub (hμ.mul hc))).congr ?_
    filter_upwards [ht] with d hd
    have he := (α.read_inner H hd.1 hd.2 hp hh μ v w).symm
    simp only [jet,fderiv_add_const] at he
    exact he
  have hsub : ContinuousAt (fun p : V => p - A x) (A x) := by fun_prop
  simpa only [Function.comp_def,add_sub_cancel] using hs.comp_of_eq hsub (sub_self _)

variable {r : Marks U F D h}

theorem Marks.Weak.constant (hr : r.Weak) (hA : A ∈ U) (x : X) (v w : E) :
    ContinuousAt (fun d : V =>
      ⟪w,(r.unit x 0 ((r.acts x 0).constant v)).val (fun y => A y + d)⟫_ℂ) 0 := by
  have h₁ := hr A hA x 0 (ContinuousLinearMap.fst ℝ ℝ X) v w
  have h₂ := hr A hA x (1,0) (ContinuousLinearMap.fst ℝ ℝ X) v w
  simp only [Acts.constant,map_sub,Submodule.coe_sub,Pi.sub_apply,inner_sub_right]
  exact h₁.sub h₂

/-- The only geometric requirements are access to a spatially constant
perturbation and the marked patch condition along that family. -/
theorem Marks.weak_at (r : Marks U F D h) (H : SmoothFamily F) (hh : h ≠ 0)
    (hr : r.Weak) (hA : A ∈ U) (x : X)
    (ht : ∀ᶠ d in 𝓝 (0 : V), (fun y => A y + d) ∈ U ∧ FitsAt F x (fun y => A y + d))
    (μ : V →L[ℝ] ℝ) (v w : E) :
    ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,fderiv ℝ A x)) v⟫_ℂ) (A x) :=
  (r.acts x 0).weak_event H hh (r.pulse x 0) ht μ v w (hr A hA x 0 μ v w)
    (hr.constant hA x v w)

#print axioms Acts.weak_event
#print axioms Marks.Weak.constant
#print axioms Marks.weak_at
end ADM.Slice.Events
