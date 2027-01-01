import SliceAdmissibleActionBase

/-! # One-site directional derivatives at the chosen surface -/
noncomputable section
namespace ADM.Slice.LocalAction
open Filter Set Pair
open ContinuousMeter (Readout Admissible Along mark mark_deriv N SmoothFamily admissible_line)
open Endpoint.TwoSite (Fits FitsAt Pulses probe probe_flat probe_swap inner_along)
open Sample.Binary (site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E}


omit [CompactSpace Ω] [TopologicalSpace Ω] in
theorem Pulse.jet_eq (hp : Pulse P l) (ha : Admissible F A) (ξ : Ω) :
    jet (deform (F ξ) P 0 A) 0 = (0,l.smulRight ((F ξ).n (jet A 0))) := by
  have hx : (0:X) ∈ site := by simp [site]
  have he := (ha.1 0 hx).self_of_nhds
  refine Prod.ext (by simp [jet,deform,hp.zero]) ?_
  change fderiv ℝ (deform (F ξ) P 0 A) 0 = l.smulRight ((F ξ).n (jet A 0))
  ext1 x
  rw [Deformation.deform_spatial he (ha.2 ξ) (hp.smooth.differentiable (by simp) 0)
    (show DifferentiableAt ℝ (0 : X → X) 0 from differentiableAt_const _)]
  simp [hp.zero,hp.slope,ContinuousLinearMap.smulRight_apply]

theorem Pulse.raised (hp : Pulse P l) (f : Frame) (A : Surface) :
    compose f 1 0 P 0 A 0 = (jet A 0).2 (f.up (jet A 0) l) := by
  simp [compose,deform,shiftBracket,lapseBracket,hp.slope,hp.zero]
  rfl

omit [CompactSpace Ω] in
theorem regular_direction (H : SmoothFamily F) (ha : Admissible F A)
    (hP : ContDiff ℝ ∞ P) (ξ : Ω) : Regular site V (deform (F ξ) P 0 A) := by
  intro x hx
  have h0 : x = 0 := by simpa [site] using hx
  subst x
  exact FitsAt.deform H ⟨ha.1 0 hx,ha.2⟩ ξ hP

omit [CompactSpace Ω] in
theorem Pulse.line_deriv (hp : Pulse P l) (H : SmoothFamily F) (ha : Admissible F A)
    (ξ : Ω) :
    HasDerivAt (fun t => jet (line A (deform (F ξ) P 0 A) t) 0)
      (0,l.smulRight ((F ξ).n (jet A 0))) 0 := by
  have hx : (0:X) ∈ site := by simp [site]
  rw [← hp.jet_eq ha ξ]
  exact Deformation.jet_line_deriv
    ((ha.1 0 hx).self_of_nhds.differentiableAt (by simp))
    (((regular_direction H ha hp.smooth ξ) 0 hx).self_of_nhds.differentiableAt (by simp))

variable (α : Acts U F D P h B 𝒟 K L R)
include α

theorem Acts.unit_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    {a : V} (he : A 0 = a) (μ : V →L[ℝ] ℝ) (v : E) :
    (K (α.center a μ v)).val A =
      (-Complex.I * (h:ℂ)) • D.avg (N F μ (jet A 0)) v := by
  rw [α.unit _ A hU ha (N F μ (jet A 0)) v]
  · simp [mark,he]
  intro ξ
  rw [H.N_apply μ ha.2]
  simpa only [deform,Pi.one_apply,Pi.zero_apply,map_zero,add_zero,one_smul]
    using mark_deriv a μ v A (deform (F ξ) 1 0 A)

theorem Acts.pulse_mark (hU : A ∈ U) (ha : Admissible F A) (hp : Pulse P l)
    (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    (L (α.center a μ v)).val A = 0 := by
  rw [α.pulse _ A hU ha 0 v]
  · simp
  intro ξ
  simpa only [deform,ContinuousMap.zero_apply,Pi.zero_apply,map_zero,zero_smul,add_zero,hp.zero]
    using mark_deriv a μ v A (deform (F ξ) P 0 A)

theorem Acts.right_mark (hU : A ∈ U) (ha : Admissible F A) (hp : Pulse P l)
    {w : C(Ω,ℝ)} (hw : ∀ ξ, μ ((jet A 0).2 ((F ξ).up (jet A 0) l)) = w ξ) (v : E) :
    (R (α.center (A 0) μ v)).val A = (h:ℂ)^2 • D.avg w v := by
  refine α.raised _ _ hU ha w v ?_
  intro ξ
  rw [← hw,← hp.raised]
  exact mark_deriv (A 0) μ v A (compose (F ξ) 1 0 P 0 A)

theorem Acts.first_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    (hp : Pulse P l) (h1 : Stays U F A 1) (μ : V →L[ℝ] ℝ) (v : E) :
    (K (L (α.center (A 0) μ v))).val A = 0 := by
  rw [α.unit _ _ hU ha 0 v]
  · simp [α.pulse_mark hU ha hp]
  intro ξ
  have hu := regular_direction H ha (show ContDiff ℝ ∞ (1 : X → ℝ) from contDiff_const) ξ
  rw [ContinuousMap.zero_apply,zero_smul]
  refine (hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq ?_
  filter_upwards [admissible_line H ha hu,h1 ξ] with t ht hUt
  exact α.pulse_mark hUt ht hp (A 0) μ v

/-- The lapse has zero value at the site. Thus the unit generator's order-zero
term vanishes along the entire short deformation, regardless of its regularity. -/
theorem Acts.cross_along (H : SmoothFamily F) (ha : Admissible F A)
    (hp : Pulse P l) (hP : Stays U F A P)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) = p η * u ξ) (v : E) :
    Along (K (α.center (A 0) μ v)).val A (fun η => deform (F η) P 0 A) p
      ((-Complex.I * (h:ℂ)) • D.avg u v) := by
  intro η
  have hs : ∀ ξ, (p η • u) ξ = μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) := fun ξ => (hm η ξ).symm
  have hd := H.deriv_N μ (hp.line_deriv H ha η) (by rw [line_zero]) ha.2 hs
  have he := Readout.deriv_apply (D:=D) hd v (-Complex.I * (h:ℂ))
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_comm] at he
  apply he.congr_of_eventuallyEq
  have hu := regular_direction H ha hp.smooth η
  filter_upwards [admissible_line H ha hu,hP η] with t ht hUt
  exact α.unit_mark H hUt ht (by simp [line_apply,deform,hp.zero]) μ v

#print axioms Pulse.jet_eq
#print axioms Pulse.raised
#print axioms Pulse.line_deriv
#print axioms Acts.first_mark
#print axioms Acts.cross_along

end ADM.Slice.LocalAction
