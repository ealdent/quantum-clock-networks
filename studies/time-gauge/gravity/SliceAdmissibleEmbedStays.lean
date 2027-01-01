import SliceAdmissibleEmbedDeck

/-! # Stability of the embedded class under actual deformations and ripples -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

variable {P : X → ℝ} {S : X → X}

theorem Lower.short_line (hl : Lower A) (hb : ContDiff ℝ ∞ B) (hp : periodic B) :
    ∀ᶠ t in 𝓝 (0:ℝ), Lower (line A B t) := by
  obtain ⟨c,hc,ha⟩ := hl
  obtain ⟨K,hK⟩ := bounded_jet hb hp
  have ht : Continuous (fun t : ℝ => ‖t‖ * K) := by fun_prop
  filter_upwards [(ht.tendsto 0).eventually (gt_mem_nhds (by simpa using hc))] with t h
  refine lower_add ha (B:=t • B) (contDiff_const.smul hb) ?_ h
  intro x
  rw [fderiv_const_smul (hb.differentiable (by simp) x)]
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((show ‖fderiv ℝ B x‖ ≤ ‖jet B x‖ from le_max_right _ _).trans (hK x)) (norm_nonneg t)

/-- One radius for both increments works simultaneously for all frequencies. -/
theorem Lower.ripples (hl : Lower A) :
    ∀ᶠ uw in 𝓝 ((0,0) : J × J), ∀ x k, Lower (A + Ripple.ripple x k uw.1 uw.2) := by
  obtain ⟨c,hc,ha⟩ := hl
  have ht : Continuous (fun uw : J × J => 5/4 * (‖uw.1‖ + ‖uw.2‖)) := by fun_prop
  filter_upwards [(ht.tendsto (0,0)).eventually (gt_mem_nhds (by simpa using hc))]
    with uw h x k
  exact lower_add ha (Ripple.smooth x k uw.1 uw.2) (Ripple.ripple_d_bound x k uw.1 uw.2) h

theorem EU.line_stays (ha : A ∈ EU F δ) (hm : Ripple.Margin F A)
    (hb : ContDiff ℝ ∞ B) (hp : periodic B) : ∀ᶠ t in 𝓝 (0:ℝ), line A B t ∈ EU F δ :=
  (Torus.line_stays ha.1 hm hb hp).and (ha.2.short_line hb hp)

theorem EU.deform_stays (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (hp : ContDiff ℝ ∞ P) (hP : periodic P)
    (hs : ContDiff ℝ ∞ S) (hS : periodic S) (ξ : Ω) :
    ∀ᶠ t in 𝓝 (0:ℝ), line A (deform (F ξ) P S A) t ∈ EU F δ :=
  EU.line_stays ha (margin_of_open ho hper ha.1) (smooth_deform ha.1 hp hs ξ)
    (periodic_deform hper ha.1 hP hS ξ)

theorem EU.stays [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (hp : ContDiff ℝ ∞ P) (hP : periodic P) :
    Stays (EU F δ) F A P :=
  EU.deform_stays H.open_common hper ha hp hP (S:=0) contDiff_const (fun _ _ => rfl)

theorem EU.stays_one [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) : Stays (EU F δ) F A 1 :=
  EU.stays H hper ha contDiff_const (fun _ _ => rfl)

theorem EU.ripples (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) : ∀ᶠ uw in 𝓝 ((0,0) : J × J), ∀ x k,
      A + Ripple.ripple x k uw.1 uw.2 ∈ EU F δ := by
  filter_upwards [Ripple.admissible ha.1.1 (margin_of_open ho hper ha.1),ha.2.ripples]
    with uw hs hl x k
  have hg := hs x k
  exact ⟨mem_of_change ha.1 hg.smooth hg.periodic_change hg.patch,hl x k⟩

theorem EU.approach [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 ((fderiv ℝ A x,fderiv ℝ A x) : J × J), ∃ T : ℕ → Surface,
      (∀ k, T k ∈ EU F δ ∧ SlopeSeparated x (Ripple.next x k) ∧ jet (T k) x = (A x,L.1)) ∧
      Tendsto (fun k => jet (T k) (Ripple.next x k)) atTop (𝓝 (A x,L.2)) := by
  let D := fderiv ℝ A x
  have hc : Continuous (fun L : J × J => (L.1 - D,L.2 - D)) := by fun_prop
  have ht : Tendsto (fun L : J × J => (L.1 - D,L.2 - D)) (𝓝 (D,D)) (𝓝 (0,0)) := by
    simpa using hc.tendsto (D,D)
  filter_upwards [ht.eventually (EU.ripples H.open_common hper ha)] with L h
  refine ⟨fun k => A + Ripple.ripple x k (L.1-D) (L.2-D),fun k =>
    ⟨h x k,Ripple.separated x k,?_⟩,?_⟩
  · simpa only [D,add_sub_cancel] using Ripple.add_left ha.1.1 x k (L.1-D) (L.2-D)
  · simpa only [D,add_sub_cancel] using Ripple.right_tendsto ha.1.1 x (L.1-D) (L.2-D)

#print axioms Lower.short_line
#print axioms Lower.ripples
#print axioms EU.deform_stays
#print axioms EU.stays
#print axioms EU.approach
end ADM.Slice.LocalAction.Torus
