import SliceAdmissibleEmbedStays
import SliceEndpointTwoSiteSurface

/-! # Smooth periodic families near a lower Lipschitz surface -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {E : D → Surface} {d₀ : D}

theorem jet_sum (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) (p : X) :
    jet (A+B) p = jet A p + jet B p :=
  Prod.ext rfl (fderiv_add (ha.differentiable (by simp) p) (hb.differentiable (by simp) p))

theorem spatial_jet_smooth (h : ContDiff ℝ ∞ (Function.uncurry E)) :
    ContDiff ℝ ∞ (fun w : D × X => jet (E w.1) w.2) := by
  have hd : ContDiff ℝ ∞ (fun w : D × X => fderiv ℝ (E w.1) w.2) := by
    apply ContDiff.fderiv (m := ∞) (f := fun w : D × X => E w.1)
      (g := Prod.snd) _ contDiff_snd (by simp)
    exact h.comp₂ contDiff_fst.fst contDiff_snd
  exact h.prodMk hd

/-- Joint smoothness on one compact spatial box controls the perturbation
and its full spatial derivative, uniformly over the whole covering space. -/
theorem small_periodic (h : ContDiff ℝ ∞ (Function.uncurry E))
    (hp : ∀ d, periodic (E d)) (h0 : E d₀ = 0) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ d in 𝓝 d₀, ∀ p, ‖jet (E d) p‖ < K := by
  have ht : ∀ᶠ d in 𝓝 d₀, ∀ p ∈ slopeBox, ‖jet (E d) p‖ < K := by
    apply (show IsCompact slopeBox from isCompact_Icc).eventually_forall_of_forall_eventually
    intro p _
    apply ((spatial_jet_smooth h).continuous.norm.tendsto (d₀,p)).eventually
      (gt_mem_nhds _)
    change ‖jet (E d₀) p‖ < K
    rw [h0]
    simpa [jet] using hk
  filter_upwards [ht] with d hd
  exact of_box (P:=fun p => ‖jet (E d) p‖ < K)
    (fun i p => congrArg (fun z : Jet => ‖z‖ < K) (periodic_jet (hp d) i p)) hd

/-- Small smooth periodic families preserve both spacelikeness and separation. -/
theorem EU.perturb (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (h : ContDiff ℝ ∞ (Function.uncurry E))
    (hp : ∀ d, periodic (E d)) (h0 : E d₀ = 0) :
    ∀ᶠ d in 𝓝 d₀, A + E d ∈ EU F δ := by
  obtain ⟨r,hr,hj⟩ := margin_of_open ho hper ha.1
  obtain ⟨c,hc,hl⟩ := ha.2
  filter_upwards [small_periodic h hp h0 (lt_min hr (half_pos hc))] with d hd
  have hs : ContDiff ℝ ∞ (E d) :=
    h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : X => (d,x)))
  refine ⟨mem_of_change ha.1 (ha.1.1.add hs) ?_ ?_,lower_add hl hs ?_ (half_lt_self hc)⟩
  · rw [add_sub_cancel_left]
    exact hp d
  · intro p
    rw [jet_sum ha.1.1 hs]
    exact hj p _ (lt_min_iff.mp (hd p)).1
  · intro p
    exact (show ‖fderiv ℝ (E d) p‖ ≤ ‖jet (E d) p‖ from le_max_right _ _).trans
      (lt_min_iff.mp (hd p)).2.le

#print axioms spatial_jet_smooth
#print axioms small_periodic
#print axioms EU.perturb
end ADM.Slice.LocalAction.Torus
