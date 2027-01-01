import SliceHolonomySite
import SliceEventsSeparated

/-! # Intrinsic comparison of arbitrary nearby slopes on the original surface -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

open LocalAction.Torus (EU Periodic Deck)
open Endpoint.TwoSite.Ripple (next next_tendsto)
variable {δ : Deck}

omit [CompactSpace Ω] in
/-- The stronger two-fixed-event version of the ripple approximation.
Although the second site varies with the index, both event values on
each ripple are exactly those on the original surface. -/
theorem ripples (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 ((jet A x).2,(jet A x).2), ∃ Y : ℕ → Surface,
      (∀ k, Y k ∈ EU F δ ∧ SlopeSeparated x (next x k) ∧
        jet (Y k) x = (A x,L.1) ∧ Y k (next x k) = A (next x k)) ∧
      Tendsto (fun k => jet (Y k) (next x k)) atTop (𝓝 (A x,L.2)) := by
  let D := fderiv ℝ A x
  have hc : Continuous (fun L : J × J => (L.1-D,L.2-D)) := by fun_prop
  have ht : Tendsto (fun L : J × J => (L.1-D,L.2-D)) (𝓝 (D,D)) (𝓝 (0,0)) := by
    simpa using hc.tendsto (D,D)
  filter_upwards [ht.eventually (EU.ripples H.open_common hper ha)] with L h
  refine ⟨fun k => A + Endpoint.TwoSite.Ripple.ripple x k (L.1-D) (L.2-D),fun k =>
    ⟨h x k,Endpoint.TwoSite.Ripple.separated x k,?_,?_⟩,?_⟩
  · simpa only [D,add_sub_cancel] using
      Endpoint.TwoSite.Ripple.add_left ha.1.1 x k (L.1-D) (L.2-D)
  · exact congrArg Prod.fst
      (Endpoint.TwoSite.Ripple.add_right ha.1.1 x k (L.1-D) (L.2-D))
  · simpa only [D,add_sub_cancel] using
      Endpoint.TwoSite.Ripple.right_tendsto ha.1.1 x (L.1-D) (L.2-D)

namespace Marks
variable (r : Marks T U F M h)
include r

theorem jet_limit (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (hs : Events.Shifts U) (hh : h ≠ 0) (ha : A ∈ U) (hg : G ∈ U)
    (he : G x = A x) {Z : ℕ → Jet} (hZ : Tendsto Z atTop (𝓝 (jet G x)))
    (μ : V →L[ℝ] ℝ) (v : E) :
    Tendsto (fun k => (M A (next x k)).avg (N F μ (Z k)) v) atTop
      (𝓝 ((M A x).avg (N F μ (jet G x)) v)) := by
  have h₁ := (r.site_limit c H hc hs hh ha hg he μ v).comp (next_tendsto x)
  have h₂ := (H.fderiv_N μ (c.common _ hg x)).continuousAt.tendsto
  have hf : Tendsto (fun k => (A (next x k),fderiv ℝ G x)) atTop (𝓝 (jet G x)) := by
    have hf' := ((c.smooth _ ha).continuous.tendsto x).comp (next_tendsto x)
    have eq : jet G x = (A x,fderiv ℝ G x) := Prod.ext he rfl
    rw [eq]
    exact hf'.prodMk_nhds tendsto_const_nhds
  have hd : Tendsto (fun k => N F μ (Z k) - N F μ (A (next x k),fderiv ℝ G x))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (h₂.comp hZ).sub (h₂.comp hf)
  have hm : Tendsto (fun k => (M A (next x k)).avg (N F μ (Z k)) -
      (M A (next x k)).avg (N F μ (A (next x k),fderiv ℝ G x))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_)
      (by simpa only [norm_zero] using hd.norm)
    rw [← map_sub]
    exact (M A (next x k)).avg_norm _
  have hv := ((show Continuous (fun W : Op E => W v) by fun_prop).tendsto 0).comp hm
  have hj : (A x,fderiv ℝ G x) = jet G x := Prod.ext he.symm rfl
  simpa only [Function.comp_def,ContinuousLinearMap.zero_apply,zero_add,
    ContinuousLinearMap.sub_apply,sub_add_cancel,hj] using hv.add h₁

end Marks

theorem near_commute (r : Marks T (EU F δ) F M h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hc : T.Coherent (EU F δ) M)
    (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h)
    (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 ((jet A x).2,(jet A x).2), ∀ μ ν : V →L[ℝ] ℝ,
      Commute ((M A x).avg (N F μ (A x,L.1))) ((M A x).avg (N F ν (A x,L.2))) := by
  have c := EU.data H hper
  have hs : Tendsto (fun L : J × J => (L.2,L.2))
      (𝓝 ((jet A x).2,(jet A x).2)) (𝓝 ((jet A x).2,(jet A x).2)) :=
    continuous_snd.continuousAt.tendsto.prodMk_nhds continuous_snd.continuousAt.tendsto
  filter_upwards [ripples H hper ha x,hs.eventually (ripples H hper ha x)] with L hL hG μ ν
  obtain ⟨Y,hY,hz⟩ := hL
  obtain ⟨G,hG',_⟩ := hG
  have hj : jet (G 0) x = (A x,L.2) := (hG' 0).2.2.1
  have he : G 0 x = A x := congrArg Prod.fst hj
  rw [← hj] at hz ⊢
  refine Events.commute_weak (l := (atTop : Filter ℕ)) (X := fun k =>
    (M A (next x k)).avg (N F ν (jet (Y k) (next x k)))) ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    obtain ⟨hk,hsep,hx,hy⟩ := hY k
    have ht := rp.commute_at c H hc r hh hk hsep μ ν
    rw [← hx]
    exact (hc.commute ha hk (congrArg Prod.fst hx.symm) hy.symm _ _).mpr ht
  · intro v w
    exact tendsto_const_nhds.inner (𝕜 := ℂ)
      (r.jet_limit c H hc (Events.shifts_EU H hper) hh ha (hG' 0).1 he hz ν v)

#print axioms ripples
#print axioms Marks.jet_limit
#print axioms near_commute
end ADM.Slice.Holonomy
