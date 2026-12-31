import SliceEventsRegularAction

/-! # Uniform admissibility of event shifts and accessibility of nearby slopes -/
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

open LocalAction (ClassData)
open LocalAction.Torus (EU Periodic Deck)

variable {δ : Deck}

/-- Shifting the event while holding its entire tangent map fixed. -/
def Shifts (U : Set Surface) : Prop :=
  ∀ A ∈ U, ∀ᶠ d in 𝓝 (0 : V), (fun y => A y + d) ∈ U

omit [CompactSpace Ω] in
theorem shifts_U (H : SmoothFamily F) (hper : Periodic F δ) :
    Shifts (LocalAction.Torus.U F δ) := by
  intro A ha
  obtain ⟨r,hr,hm⟩ := LocalAction.Torus.margin H hper ha
  filter_upwards [Metric.ball_mem_nhds (0 : V) hr] with d hd
  have he : ‖((d,0) : Jet)‖ < r := by
    simpa [Prod.norm_def] using hd
  refine ⟨ha.1.add contDiff_const,?_,?_⟩
  · intro i x
    dsimp only
    rw [ha.2.1 i x,add_right_comm]
  · intro x
    have h := hm x (d,0) he
    simpa only [jet,fderiv_add_const,Prod.mk_add_mk,add_zero] using h

omit [CompactSpace Ω] in
theorem shifts_EU (H : SmoothFamily F) (hper : Periodic F δ) :
    Shifts (EU F δ) := by
  intro A ha
  obtain ⟨c,hc,hl⟩ := ha.2
  filter_upwards [shifts_U H hper A ha.1] with d hd
  refine ⟨hd,c,hc,?_⟩
  intro x y
  simpa only [add_sub_add_right_eq_sub] using hl x y

theorem Marks.weak_reach (r : Marks U F D h) (H : SmoothFamily F) (hh : h ≠ 0)
    (hr : r.Weak) (c : ClassData U F) (hs : Shifts U) (A : Surface) (x : X)
    (ha : ∀ᶠ L in 𝓝 (fderiv ℝ A x), ∃ G ∈ U, jet G x = (A x,L)) :
    ∀ᶠ L in 𝓝 (fderiv ℝ A x), ∀ (μ : V →L[ℝ] ℝ) (v w : E),
      ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,L)) v⟫_ℂ) (A x) := by
  filter_upwards [ha] with L hl μ v w
  obtain ⟨G,hG,hj⟩ := hl
  have ht := r.weak_at H hh hr hG x ((hs G hG).mono fun _ hd =>
    ⟨hd,Eventually.of_forall (fun _ => (c.smooth _ hd).contDiffAt),c.common _ hd x⟩) μ v w
  obtain ⟨hx,hL⟩ := Prod.mk.inj hj
  rwa [hx,hL] at ht

theorem Marks.weak_U (r : Marks (LocalAction.Torus.U F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hh : h ≠ 0) (hr : r.Weak)
    (ha : A ∈ LocalAction.Torus.U F δ) (x : X) :
    ∀ᶠ L in 𝓝 (fderiv ℝ A x), ∀ (μ : V →L[ℝ] ℝ) (v w : E),
      ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,L)) v⟫_ℂ) (A x) := by
  refine r.weak_reach H hh hr (LocalAction.Torus.U.data H hper) (shifts_U H hper) A x ?_
  have ht := (continuous_id.prodMk continuous_id).tendsto (fderiv ℝ A x)
  filter_upwards [ht.eventually (LocalAction.Torus.approach H hper ha x)] with L hL
  obtain ⟨T,hT,_⟩ := hL
  exact ⟨T 0,(hT 0).1,(hT 0).2.2⟩

theorem Marks.weak_EU (r : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hh : h ≠ 0) (hr : r.Weak) (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 (fderiv ℝ A x), ∀ (μ : V →L[ℝ] ℝ) (v w : E),
      ContinuousAt (fun p : V => ⟪w,(D p).avg (N F μ (p,L)) v⟫_ℂ) (A x) := by
  refine r.weak_reach H hh hr (EU.data H hper) (shifts_EU H hper) A x ?_
  have ht := (continuous_id.prodMk continuous_id).tendsto (fderiv ℝ A x)
  filter_upwards [ht.eventually (EU.approach H hper ha x)] with L hL
  obtain ⟨T,hT,_⟩ := hL
  exact ⟨T 0,(hT 0).1,(hT 0).2.2⟩

#print axioms shifts_U
#print axioms shifts_EU
#print axioms Marks.weak_reach
#print axioms Marks.weak_U
#print axioms Marks.weak_EU
end ADM.Slice.Events
