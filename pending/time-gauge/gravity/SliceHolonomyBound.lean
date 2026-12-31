import SliceHolonomyPath

/-! # Anchored commutator estimates without path independence -/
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

open LocalAction.Torus (EU spatial chord)
open Events (LocalAt)
variable {b a s t : ℝ} {f g : C(Ω,ℝ)} {B : Surface} {i j : X}

/-- Commutation on the realizing surface. The pair of events can actually be
represented by any two labels of any admitted surface through them. -/
theorem ViaCone.joint (hv : ViaCone F T M b a) (hc : T.Coherent (EU F spatial) M)
    (hsb : |s-b| < a) (hts : |t-s| < a * chord x y)
    (hf : LocalAt F (jet (horizontal s) x) f)
    (hg : LocalAt F (jet (horizontal t) y) g)
    (hb : B ∈ EU F spatial) (hx : B i = (s,x)) (hy : B j = (t,y)) :
    Commute ((M B i).avg f) ((M B j).avg g) := by
  obtain ⟨hs,ht,C,hC,hx',hy',hr⟩ := hv x y s t hsb hts
  have he := hr hf hg
  have h₁ : horizontal s x = C x := congrArg Prod.fst hx'.symm
  have h₂ : C y = horizontal t y := congrArg Prod.fst hy'
  rw [hc.eq hC ht h₂,← hc.eq hs hC h₁,T.across_commute] at he
  have e₁ : B i = C x := hx.trans h₁
  have e₂ : B j = C y := hy.trans h₂.symm
  rw [← hc.eq hb hC e₁,← hc.eq hb hC e₂,T.across_commute]
  exact he

/-- Only the second reading is sent on a detour. The first reading goes
directly to O. Both routes share the last leg into the anchor. -/
theorem Transport.Coherent.detour_commute (hc : T.Coherent U M)
    (ha : A ∈ U) (hb : B ∈ U) (hg : G ∈ U) (hx : B i = A x) (hy : B j = G y)
    (he : Commute ((M B i).avg f) ((M B j).avg g)) (O : Surface) :
    Commute (T.across O A ((M A x).avg f)) (T.detour O A B G ((M G y).avg g)) := by
  rw [Transport.detour,T.across_commute,hc.eq hb hg hy,← hc.eq ha hb hx.symm,T.across_commute]
  exact he

/-- Cost of using the direct path for the second reading as well. -/
theorem ViaCone.detour_bound (hv : ViaCone F T M b a) (hc : T.Coherent (EU F spatial) M)
    (O : Surface) (hsb : |s-b| < a) (hts : |t-s| < a * chord x y)
    (hf : LocalAt F (jet (horizontal s) x) f)
    (hg : LocalAt F (jet (horizontal t) y) g)
    (hb : B ∈ EU F spatial) (hx : B i = (s,x)) (hy : B j = (t,y)) :
    let X := (T.horizontalRead M O (s,x)).avg f
    let Y := (T.horizontalRead M O (t,y)).avg g
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y -
      T.detour O (horizontal s) B (horizontal t) ((M (horizontal t) y).avg g)‖ := by
  obtain ⟨hs,ht,_⟩ := hv x y s t hsb hts
  exact Transport.commutator_le_gap (hc.detour_commute (x := x) (y := y) hs hb ht hx hy
    (hv.joint hc hsb hts hf hg hb hx hy) O)

theorem ViaCone.loop_bound (hv : ViaCone F T M b a) (hc : T.Coherent (EU F spatial) M)
    (O : Surface) (hsb : |s-b| < a) (hts : |t-s| < a * chord x y)
    (hf : LocalAt F (jet (horizontal s) x) f)
    (hg : LocalAt F (jet (horizontal t) y) g)
    (hb : B ∈ EU F spatial) (hx : B i = (s,x)) (hy : B j = (t,y)) :
    let X := (T.horizontalRead M O (s,x)).avg f
    let Y := (T.horizontalRead M O (t,y)).avg g
    let R := (M (horizontal t) y).avg g
    let J := T.around O (horizontal s) B (horizontal t)
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖R * J - J * R‖ := by
  dsimp only
  rw [← T.disagreement O (horizontal s) B (horizontal t)]
  exact hv.detour_bound hc O hsb hts hf hg hb hx hy

/-- The reverse estimate holds on the very same cone. In particular,
a second time-window condition based at t is not needed. -/
theorem ViaCone.loop_bound_symm (hv : ViaCone F T M b a) (hc : T.Coherent (EU F spatial) M)
    (O : Surface) (hsb : |s-b| < a) (hts : |t-s| < a * chord x y)
    (hf : LocalAt F (jet (horizontal s) x) f)
    (hg : LocalAt F (jet (horizontal t) y) g)
    (hb : B ∈ EU F spatial) (hx : B i = (s,x)) (hy : B j = (t,y)) :
    let X := (T.horizontalRead M O (s,x)).avg f
    let Y := (T.horizontalRead M O (t,y)).avg g
    let R := (M (horizontal s) x).avg f
    let J := T.around O (horizontal t) B (horizontal s)
    ‖X * Y - Y * X‖ ≤ 2 * ‖Y‖ * ‖R * J - J * R‖ := by
  obtain ⟨hs,ht,_⟩ := hv x y s t hsb hts
  dsimp only
  rw [← T.disagreement O (horizontal t) B (horizontal s),norm_sub_rev]
  exact Transport.commutator_le_gap (hc.detour_commute (x := y) (y := x) ht hb hs hy hx
    (hv.joint hc hsb hts hf hg hb hx hy).symm O)

#print axioms ViaCone.joint
#print axioms Transport.Coherent.detour_commute
#print axioms ViaCone.detour_bound
#print axioms ViaCone.loop_bound
#print axioms ViaCone.loop_bound_symm
end ADM.Slice.Holonomy
