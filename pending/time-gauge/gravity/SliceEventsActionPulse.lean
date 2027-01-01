import SliceEventsActionBase

/-! # A periodic localized lapse pair with independently prescribed slope -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout Along N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses probe probe_flat probe_swap inner_along periodic)
open LocalAction (LawAt Stays ClassData Flat)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E} {k : ℂ}


/-- Both lapses are periodic, have the specified germs at x and vanish
simultaneously on a neighborhood of a different point. -/
theorem pulses_exist (x : X) (l : Cov) :
    ∃ Q P, Pulse x Q P l ∧ periodic Q ∧ periodic P := by
  obtain ⟨Q,W,h,hQ,_⟩ := Endpoint.TwoSite.pulses_exist
    (Endpoint.TwoSite.Ripple.separated x 0)
  obtain ⟨G,hG,hg⟩ := LocalAction.Torus.pulse l
  let R : X → ℝ := fun z => G (z - x)
  let P : X → ℝ := fun z => Q z * R z
  have hs : ContDiff ℝ ∞ R := hG.smooth.comp (contDiff_id.sub contDiff_const)
  have hloc : P =ᶠ[𝓝 x] R := h.left₁.mono (fun y hy => by simp [P,hy])
  have hd : HasFDerivAt (fun y : X => y-x) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).sub_const x
  have hg' : HasFDerivAt G l (x-x) := by
    rw [sub_self,← hG.slope]
    exact (hG.smooth.differentiable (by simp) 0).hasFDerivAt
  refine ⟨Q,P,⟨h.smooth₁,h.smooth₁.mul hs,h.left₁,?_,?_,?_⟩,hQ,?_⟩
  · simp [P,R,hG.zero]
  · rw [hloc.fderiv_eq]
    exact (hg'.comp (f := fun y : X => y - x) x hd).fderiv
  · exact ⟨_,Endpoint.TwoSite.Ripple.separated x 0,
      h.right₁.mono fun y hy => ⟨hy,by simp [P,hy]⟩⟩
  intro i z
  unfold P R
  rw [hQ i z,add_sub_right_comm,hg i _]

omit [CompleteSpace E] in
theorem mark_deriv (x : X) (a : V) (μ : V →L[ℝ] ℝ) (v : E) (A Z : Surface) :
    HasDerivAt (fun t => mark x a μ v (line A Z t)) (μ (Z x) • v) 0 :=
  (Endpoint.TwoSite.component_deriv (fun _ => a) A Z x μ).smul_const v

omit [CompactSpace Ω] [TopologicalSpace Ω] in
theorem Pulse.jet_eq (hp : Pulse x Q P l) (ha : FitsAt F x A) (ξ : Ω) :
    jet (deform (F ξ) P 0 A) x = (0,l.smulRight ((F ξ).n (jet A x))) := by
  have he := ha.1.self_of_nhds
  refine Prod.ext (by simp [jet,deform,hp.zero]) ?_
  change fderiv ℝ (deform (F ξ) P 0 A) x = l.smulRight ((F ξ).n (jet A x))
  ext1 y
  rw [Deformation.deform_spatial he (ha.2 ξ) (hp.smooth.differentiable (by simp) x)
    (show DifferentiableAt ℝ (0 : X → X) x from differentiableAt_const _)]
  simp [hp.zero,hp.slope,ContinuousLinearMap.smulRight_apply]

theorem Pulse.raised (hp : Pulse x Q P l) (f : Frame) (A : Surface) :
    compose f Q 0 P 0 A x = (jet A x).2 (f.up (jet A x) l) := by
  simp [compose,deform,shiftBracket,lapseBracket,hp.slope,hp.zero,hp.one.self_of_nhds]
  rfl

omit [CompactSpace Ω] in
theorem Pulse.line_deriv (hp : Pulse x Q P l) (H : SmoothFamily F) (ha : FitsAt F x A)
    (ξ : Ω) :
    HasDerivAt (fun t => jet (line A (deform (F ξ) P 0 A) t) x)
      (0,l.smulRight ((F ξ).n (jet A x))) 0 := by
  rw [← hp.jet_eq ha ξ]
  exact Deformation.jet_line_deriv
    (ha.1.self_of_nhds.differentiableAt (by simp))
    ((ha.deform H ξ hp.smooth).self_of_nhds.differentiableAt (by simp))

#print axioms pulses_exist
#print axioms mark_deriv
#print axioms Pulse.jet_eq
#print axioms Pulse.raised
#print axioms Pulse.line_deriv

end ADM.Slice.Events
