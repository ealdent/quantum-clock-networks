import SliceEventsHorizontal
import SliceAdmissiblePeriod

/-! # A horizontal point component of the metric as a local observable -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Events
open Pair ContinuousMeter LocalAction.Torus Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : V → Readout Ω E} {h : ℝ}
  {x y : X} {A : Surface} {δ : Deck}

open Lorentz (induced induced_apply)
open LocalAction (recover_induced)

omit [CompactSpace Ω] in
theorem along_entry {Z : Type} [TopologicalSpace Z] (H : SmoothFamily F)
    (σ : Z → Ω) (τ : Z → ℝ) (x : Z → X)
    (hs : Continuous σ) (ht : Continuous τ) (hx : Continuous x)
    (hc : ∀ i, jet (horizontal (τ i)) (x i) ∈ Multi.common F) (v w : X) :
    Continuous (fun i => (F (σ i)).g (τ i,x i) (0,v) (0,w)) := by
  have hu := along_up H σ τ x hs ht hx hc
  have hi : Continuous (fun i => induced (F (σ i)).g (jet (horizontal (τ i)) (x i))) := by
    refine Continuous.congr (f := fun i =>
      ((F (σ i)).up (jet (horizontal (τ i)) (x i))).inverse) ?_
        fun i => (recover_induced (hc i (σ i))).2
    rw [continuous_iff_continuousAt]
    intro i
    exact ((recover_induced (hc i (σ i))).1.contDiffAt_map_inverse (n:=1)).continuousAt.comp
      (f := fun l => (F (σ l)).up (jet (horizontal (τ l)) (x l))) hu.continuousAt
  apply ((hi.clm_apply (continuous_const (y:=v))).clm_apply
    (continuous_const (y:=w))).congr
  intro i
  rw [induced_apply,jet,horizontal_space,horizontal_space]
  rfl

variable {t : ℝ}

open Classical in
def component (F : Ω → Frame) (t : ℝ) (x v w : X) : C(Ω,ℝ) :=
  if h : Continuous (fun ξ => (F ξ).g (t,x) (0,v) (0,w)) then
    ⟨_,h⟩ else 0

omit [CompactSpace Ω] in
theorem component_eq (H : SmoothFamily F) (ht : horizontal t ∈ EU F δ) (x v w : X) (ξ : Ω) :
    component F t x v w ξ = (F ξ).g (t,x) (0,v) (0,w) := by
  have h := along_entry H id (fun _ => t) (fun _ => x) continuous_id continuous_const
    continuous_const (fun _ => ht.1.2.2 x) v w
  change Continuous (fun η => (F η).g (t,x) (0,v) (0,w)) at h
  rw [component,dif_pos h]
  rfl

omit [CompactSpace Ω] in
theorem component_local (F : Ω → Frame) (t : ℝ) (x v w : X) :
    LocalAt F (jet (horizontal t) x) (component F t x v w) := by
  intro ξ η he
  have hg : (F ξ).g (t,x) = (F η).g (t,x) := (Prod.mk.inj he).1
  rw [component]
  split
  · simp only [ContinuousMap.coe_mk,hg]
  rfl
#print axioms along_entry
#print axioms component_eq
#print axioms component_local

end Events

end ADM.Slice
