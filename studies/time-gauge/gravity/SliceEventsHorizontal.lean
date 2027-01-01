import SliceEventsCone
import SliceAdmissibleField

/-! # Joint regularity of the inverse spatial metric for variable horizontal time -/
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
variable {Z : Type} [TopologicalSpace Z] {b t : ℝ}

omit [CompactSpace Ω] in
theorem horizontal_near (H : SmoothFamily F) (hp : Periodic F δ)
    (ha : horizontal b ∈ EU F δ) :
    ∀ᶠ r in 𝓝 b, horizontal r ∈ EU F δ := by
  have hd : Tendsto (fun r : ℝ => (r-b,(0:X))) (𝓝 b) (𝓝 (0:V)) := by
    simpa using ((continuous_id.sub (continuous_const (y:=b))).prodMk
      (continuous_const (y:=(0:X)))).tendsto b
  filter_upwards [hd.eventually (shifts_EU H hp _ ha)] with r hr
  have he : horizontal r = fun y => horizontal b y + (r-b,(0:X)) := by
    funext y
    simp [horizontal, Prod.mk_add_mk]
  rwa [he]

omit [CompactSpace Ω] in
theorem along_up (H : SmoothFamily F)
    (σ : Z → Ω) (τ : Z → ℝ) (x : Z → X)
    (hs : Continuous σ) (ht : Continuous τ) (hx : Continuous x)
    (hc : ∀ i, jet (horizontal (τ i)) (x i) ∈ Multi.common F) :
    Continuous (fun i => (F (σ i)).up (jet (horizontal (τ i)) (x i))) := by
  let p := fun i => (σ i,jet (horizontal (τ i)) (x i))
  have hp : Continuous p := by
    have he (i : Z) : fderiv ℝ (horizontal (τ i)) (x i) = fderiv ℝ (horizontal 0) 0 := by
      exact ContinuousLinearMap.ext fun v => (horizontal_space _ _ v).trans
        (horizontal_space _ _ v).symm
    unfold p jet
    simp only [he,horizontal_apply]
    exact hs.prodMk ((ht.prodMk hx).prodMk continuous_const)
  have hm : ∀ i, p i ∈ univ ×ˢ Multi.common F := fun i => ⟨mem_univ _,hc i⟩
  have hn := H.normal.comp_continuous hp hm
  have hd := H.derivative.comp_continuous hp hm
  apply continuous_clm_apply.mpr
  intro l
  have he := hd.clm_apply ((continuous_const (y:=(0:V))).prodMk
    (((ContinuousLinearMap.smulRightL ℝ X V) l).continuous.comp hn))
  apply he.snd.congr
  intro i
  change (fderiv ℝ (F (σ i)).n (jet (horizontal (τ i)) (x i))
    (0,l.smulRight ((F (σ i)).n (jet (horizontal (τ i)) (x i))))).2 = _
  rw [(F (σ i)).dn_tilt (hc i (σ i))]
  exact congrArg Prod.snd (horizontal_space (τ i) (x i) _)
#print axioms horizontal_near
#print axioms along_up

end Events

end ADM.Slice
