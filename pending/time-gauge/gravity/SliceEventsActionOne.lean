import SliceEventsActionPulse

/-! # The mixed first-order action with event-dependent readout -/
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


variable (α : Acts U F D x Q P h B 𝒟 K L R)
include α

theorem Acts.unit_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) {a : V} (he : A x = a) (μ : V →L[ℝ] ℝ) (v : E) :
    (K (α.center a μ v)).val A =
      (-Complex.I * (h:ℂ)) • (D (A x)).avg (N F μ (jet A x)) v := by
  rw [α.unit _ A hU ha (N F μ (jet A x)) v]
  · simp [mark,he]
  intro ξ
  rw [H.N_apply μ ha.2]
  simpa only [deform,hp.one.self_of_nhds,Pi.zero_apply,map_zero,add_zero,one_smul]
    using mark_deriv x a μ v A (deform (F ξ) Q 0 A)

theorem Acts.pulse_mark (hU : A ∈ U) (ha : FitsAt F x A) (hp : Pulse x Q P l)
    (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    (L (α.center a μ v)).val A = 0 := by
  rw [α.pulse _ A hU ha 0 v]
  · simp
  intro ξ
  simpa only [deform,ContinuousMap.zero_apply,Pi.zero_apply,map_zero,zero_smul,add_zero,hp.zero]
    using mark_deriv x a μ v A (deform (F ξ) P 0 A)

theorem Acts.right_mark (hU : A ∈ U) (ha : FitsAt F x A) (hp : Pulse x Q P l)
    {w : C(Ω,ℝ)} (hw : ∀ ξ, μ ((jet A x).2 ((F ξ).up (jet A x) l)) = w ξ) (v : E) :
    (R (α.center (A x) μ v)).val A = (h:ℂ)^2 • (D (A x)).avg w v := by
  refine α.raised _ _ hU ha w v ?_
  intro ξ
  rw [← hw,← hp.raised]
  exact mark_deriv x (A x) μ v A (compose (F ξ) Q 0 P 0 A)

theorem Acts.first_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) (h1 : Stays U F A Q) (μ : V →L[ℝ] ℝ) (v : E) :
    (K (L (α.center (A x) μ v))).val A = 0 := by
  rw [α.unit _ _ hU ha 0 v]
  · simp [α.pulse_mark hU ha hp]
  intro ξ
  have hu := ha.deform H ξ hp.plateau
  rw [ContinuousMap.zero_apply,zero_smul]
  refine (hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq ?_
  filter_upwards [ha.near H hu,h1 ξ] with t ht hUt
  exact α.pulse_mark hUt ht hp (A x) μ v

/-- The lapse has zero value at the site. Thus the unit generator's order-zero
term vanishes along the entire short deformation. The event, hence the
readout, stays exactly fixed. No derivative of the readout is used. -/
theorem Acts.cross_along (H : SmoothFamily F) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) (hP : Stays U F A P)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ) (v : E) :
    Along (K (α.center (A x) μ v)).val A (fun η => deform (F η) P 0 A) p
      ((-Complex.I * (h:ℂ)) • (D (A x)).avg u v) := by
  intro η
  have hs : ∀ ξ, (p η • u) ξ = μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) := fun ξ => (hm η ξ).symm
  have hd := H.deriv_N μ (hp.line_deriv H ha η) (by rw [line_zero]) ha.2 hs
  have he := Readout.deriv_apply (D:=D (A x)) hd v (-Complex.I * (h:ℂ))
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_comm] at he
  apply he.congr_of_eventuallyEq
  have hu := ha.deform H η hp.smooth
  filter_upwards [ha.near H hu,hP η] with t ht hUt
  have he0 : line A (deform (F η) P 0 A) t x = A x := by simp [line_apply,deform,hp.zero]
  simpa only [he0] using α.unit_mark H hUt ht hp he0 μ v


#print axioms Acts.unit_mark
#print axioms Acts.pulse_mark
#print axioms Acts.right_mark
#print axioms Acts.first_mark
#print axioms Acts.cross_along

end ADM.Slice.Events
