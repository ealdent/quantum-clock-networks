import SliceEventsReachBase

/-! # Independent nearby jets on one globally admitted embedded lift -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

variable {x y : X} {P Q : X → ℝ}

private abbrev Params := (X × X) × Jet × Jet

private def patch (P Q : X → ℝ) (d : Params) : Surface :=
  realize P Q d.1.1 d.1.2 d.2.1 d.2.2

private theorem patch_smooth (hp : Pulses P Q x y) :
    ContDiff ℝ ∞ (Function.uncurry (patch P Q)) := by
  have h₁ : ContDiff ℝ ∞ (fun d : Params × X => germ d.1.1.1 d.1.2.1 d.2) := by
    unfold germ
    fun_prop
  have h₂ : ContDiff ℝ ∞ (fun d : Params × X => germ d.1.1.2 d.1.2.2 d.2) := by
    unfold germ
    fun_prop
  exact ((hp.smooth₁.comp contDiff_snd).smul h₁).add ((hp.smooth₂.comp contDiff_snd).smul h₂)

private theorem nearby_pulses (hp : Pulses P Q x y) :
    ∀ᶠ u in 𝓝 (x,y), Pulses P Q u.1 u.2 := by
  have hx := continuous_fst.tendsto (x,y)
  have hy := continuous_snd.tendsto (x,y)
  filter_upwards [hx.eventually hp.left₁.eventually_nhds,hx.eventually hp.left₂.eventually_nhds,
      hy.eventually hp.right₁.eventually_nhds,hy.eventually hp.right₂.eventually_nhds]
    with u h₁ h₂ h₃ h₄
  exact ⟨hp.smooth₁,hp.smooth₂,h₁,h₂,h₃,h₄⟩

/-- The two base sites can move too. The same two masks apply near the original
pair, while each local sine function is centered at its new site. -/
theorem EU.reach_near (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y) :
    ∀ᶠ p in 𝓝 ((x,y),jet A x,jet A y), ∃ B ∈ EU F δ,
      jet B p.1.1 = p.2.1 ∧ jet B p.1.2 = p.2.2 := by
  obtain ⟨P,Q,hp,hP,hQ⟩ := pulses_exist hxy
  have hE := EU.perturb ho hper ha (patch_smooth hp)
    (fun d => realize_periodic hP hQ d.1.1 d.1.2 d.2.1 d.2.2)
    (d₀:=((x,y),0,0)) (by funext p; simp [patch,realize,germ])
  let adjust := fun p : Params => (p.1,p.2.1 - jet A p.1.1,p.2.2 - jet A p.1.2)
  have hj := jet_continuous ha.1.1
  have hc : Continuous adjust := by unfold adjust; fun_prop
  have ht : Tendsto adjust (𝓝 ((x,y),jet A x,jet A y)) (𝓝 ((x,y),0,0)) := by
    simpa [adjust] using hc.tendsto ((x,y),jet A x,jet A y)
  filter_upwards [ht.eventually hE,
    (continuous_fst.tendsto ((x,y),jet A x,jet A y)).eventually (nearby_pulses hp)] with p h he
  let z := p.2.1 - jet A p.1.1
  let w := p.2.2 - jet A p.1.2
  refine ⟨A + realize P Q p.1.1 p.1.2 z w,h,?_⟩
  rw [jet_sum ha.1.1 (realize_smooth he z w),jet_sum ha.1.1 (realize_smooth he z w),
    (realize_jets he z w).1,(realize_jets he z w).2]
  exact ⟨add_sub_cancel _ _,add_sub_cancel _ _⟩

theorem EU.reach [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y) :
    ∀ᶠ p in 𝓝 (jet A x,jet A y), ∃ B ∈ EU F δ, jet B x = p.1 ∧ jet B y = p.2 := by
  have hc : Continuous (fun p : Jet × Jet => ((x,y),p)) := continuous_const.prodMk continuous_id
  exact (hc.tendsto (jet A x,jet A y)).eventually (EU.reach_near H.open_common hper ha hxy)

#print axioms EU.reach_near
#print axioms EU.reach
end ADM.Slice.LocalAction.Torus
