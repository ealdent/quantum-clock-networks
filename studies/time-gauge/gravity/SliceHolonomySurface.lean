import SliceHolonomyNear

/-! # Sharpness and spatial commutation intrinsic to each embedded surface -/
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
open Events (SharpAt LocalAt)
variable {δ : Deck}

namespace Marks

variable (r : Marks T (EU F δ) F M h)

theorem near_laws (H : SmoothFamily F) (hper : Periodic F δ)
    (hc : T.Coherent (EU F δ) M) (hh : h ≠ 0) (hj : r.Central)
    (he : r.Exact) (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 (jet A x).2, LawAt F (M A x) (A x,L) := by
  have hd : Tendsto (fun L : J => (L,L)) (𝓝 (jet A x).2)
      (𝓝 ((jet A x).2,(jet A x).2)) := tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [hd.eventually (ripples H hper ha x)] with L hL
  obtain ⟨Y,hY,_⟩ := hL
  have hx : jet (Y 0) x = (A x,L) := (hY 0).2.2.1
  have hy : A x = Y 0 x := congrArg Prod.fst hx.symm
  have h₁ := r.lawAt (EU.data H hper) H hc hh hj he (hY 0).1 x
  rw [hx] at h₁
  exact hc.lawAt ha (hY 0).1 hy h₁

/-- Every test needed for the signed criterion is in the single algebra
of the marked surface. No common reference surface is postulated. -/
theorem sharp_at (H : SmoothFamily F) (hper : Periodic F δ)
    (hc : T.Coherent (EU F δ) M) (ξ₀ : Ω) (hh : h ≠ 0)
    (rp : Paired T (EU F δ) F M h) (hj : r.Central) (he : r.Exact)
    (ha : A ∈ EU F δ) (x : X) :
    SharpAt (M A x) F (jet A x) := by
  have hz := (EU.data H hper).common A ha x
  obtain ⟨ε,hε,hc'⟩ := Metric.mem_nhds_iff.mp (near_commute r H hper hc hh rp ha x)
  let S : Set C(Ω,ℝ) := {f | ∃ L ∈ Metric.ball (jet A x).2 ε, ∃ μ, f = N F μ (A x,L)}
  apply Signed.sharp_of_tests H hz ξ₀
  refine Events.signed_tests H hz ξ₀ (S := S) ?_ ?_ (r.near_laws H hper hc hh hj he ha x)
  · rintro _ ⟨L,hL,μ,rfl⟩ _ ⟨R,hR,ν,rfl⟩
    exact hc' (a := (L,R)) (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hL hR) μ ν
  · filter_upwards [Metric.ball_mem_nhds (jet A x).2 hε] with L hL μ
    exact ⟨L,hL,μ,rfl⟩

theorem exact_iff_sharp (H : SmoothFamily F) (hper : Periodic F δ)
    (hc : T.Coherent (EU F δ) M) (ξ₀ : Ω) (hh : h ≠ 0)
    (rp : Paired T (EU F δ) F M h) (hj : r.Central) :
    r.Exact ↔ ∀ A ∈ EU F δ, ∀ x, SharpAt (M A x) F (jet A x) := by
  refine ⟨fun he _ ha x => r.sharp_at H hper hc ξ₀ hh rp hj he ha x,?_⟩
  intro hs
  have c := EU.data H hper
  exact (r.exact_iff_central c H hc hh (fun A ha x =>
    (hs _ ha x).mark_law (c.common A ha x))).mpr hj

include r in
/-- Both events are preserved, so the same direct comparison transports
both operators together, irrespective of triangle holonomy. -/
theorem normal_near (H : SmoothFamily F) (hper : Periodic F δ)
    (hc : T.Coherent (EU F δ) M) (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h)
    (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y) :
    ∀ᶠ z in 𝓝 ((jet A x).2,(jet A y).2), ∀ μ ν : V →L[ℝ] ℝ,
      Commute ((M A x).avg (N F μ (A x,z.1))) ((M A y).avg (N F ν (A y,z.2))) := by
  let g : J × J → Jet × Jet := fun z => ((A x,z.1),(A y,z.2))
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝 ((jet A x).2,(jet A y).2)) (𝓝 (jet A x,jet A y)) :=
    hg.tendsto _
  filter_upwards [ht.eventually (EU.reach H hper ha hxy)] with z hz μ ν
  obtain ⟨B,hB,hx,hy⟩ := hz
  have hk := rp.commute_at (EU.data H hper) H hc r hh hB hxy μ ν
  rw [hx,hy] at hk
  have hx' : A x = B x := congrArg Prod.fst hx.symm
  have hy' : A y = B y := congrArg Prod.fst hy.symm
  exact (hc.commute ha hB hx' hy' _ _).mpr hk

theorem separated (H : SmoothFamily F) (hper : Periodic F δ)
    (hc : T.Coherent (EU F δ) M) (ξ₀ : Ω) (hh : h ≠ 0)
    (rp : Paired T (EU F δ) F M h) (hj : r.Central) (he : r.Exact)
    (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y)
    {f g : C(Ω,ℝ)} (hf : LocalAt F (jet A x) f) (hg : LocalAt F (jet A y) g) :
    Commute ((M A x).avg f) ((M A y).avg g) := by
  have hs (z : X) := r.sharp_at H hper hc ξ₀ hh rp hj he ha z
  exact Events.commute H (ha.1.2.2 x) (ha.1.2.2 y) (hs x) (hs y)
    (r.normal_near H hper hc hh rp ha hxy) hf hg

#print axioms near_laws
#print axioms sharp_at
#print axioms exact_iff_sharp
#print axioms separated
end Marks
end ADM.Slice.Holonomy
