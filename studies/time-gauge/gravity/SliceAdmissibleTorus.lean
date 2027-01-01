import SliceAdmissibleTorusMargin

/-! # Actual lapse and shift deformations stay in the equivariant class -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A : Surface}
  {P : X → ℝ} {S : X → X}

theorem smooth_deform (ha : A ∈ U F δ) (hp : ContDiff ℝ ∞ P)
    (hs : ContDiff ℝ ∞ S) (ξ : Ω) : ContDiff ℝ ∞ (deform (F ξ) P S A) := by
  have hd := (contDiff_infty_iff_fderiv.mp ha.1).2
  have hj : ContDiff ℝ ∞ (jet A) := ha.1.prodMk hd
  have hn : ContDiff ℝ ∞ ((F ξ).n ∘ jet A) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => ((F ξ).smoothAt (ha.2.2 x ξ)).comp x hj.contDiffAt
  exact (hp.smul hn).add (hd.clm_apply hs)

theorem periodic_deform (hper : Periodic F δ) (ha : A ∈ U F δ)
    (hP : periodic P) (hS : periodic S) (ξ : Ω) : periodic (deform (F ξ) P S A) := by
  intro i x
  have he : fderiv ℝ A (x + step i) = fderiv ℝ A x :=
    (congrArg Prod.snd (ha.2.1.jet_shift i x)).trans (add_zero _)
  change deform (F ξ) P S A (x + step i) = _
  rw [deform,ha.2.1.jet_shift,hper.normal i _ (ha.2.2 x) ξ,he,step,hP i x,hS i x,deform]

theorem deform_stays (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ U F δ) (hp : ContDiff ℝ ∞ P) (hP : periodic P)
    (hs : ContDiff ℝ ∞ S) (hS : periodic S) (ξ : Ω) :
    ∀ᶠ t in 𝓝 (0:ℝ), line A (deform (F ξ) P S A) t ∈ U F δ :=
  line_stays ha (margin_of_open ho hper ha) (smooth_deform ha hp hs ξ)
    (periodic_deform hper ha hP hS ξ)

theorem stays_of_open (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ U F δ) (hp : ContDiff ℝ ∞ P) (hP : periodic P) :
    Stays (U F δ) F A P :=
  deform_stays ho hper ha hp hP (S:=0) contDiff_const (fun _ _ => rfl)

theorem stays [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ U F δ) (hp : ContDiff ℝ ∞ P) (hP : periodic P) :
    Stays (U F δ) F A P :=
  stays_of_open H.open_common hper ha hp hP

theorem stays_one [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ U F δ) : Stays (U F δ) F A 1 :=
  stays H hper ha contDiff_const (fun _ _ => rfl)

/-- Two nearby slopes at one event arise as a limit of separated sites
on globally admissible surfaces with the same deck translations. -/
theorem approach [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ U F δ) (x : X) :
    ∀ᶠ L in 𝓝 ((fderiv ℝ A x,fderiv ℝ A x) : J × J), ∃ T : ℕ → Surface,
      (∀ k, T k ∈ U F δ ∧ SlopeSeparated x (Ripple.next x k) ∧ jet (T k) x = (A x,L.1)) ∧
      Tendsto (fun k => jet (T k) (Ripple.next x k)) atTop (𝓝 (A x,L.2)) := by
  filter_upwards [Ripple.approach ha.1 (margin H hper ha) x] with L h
  obtain ⟨T,ht,he⟩ := h
  refine ⟨T,fun k => ?_,he⟩
  obtain ⟨hs,hp,hg,hh⟩ := ht k
  exact ⟨mem_of_change ha hs hp hg,hh⟩

#print axioms smooth_deform
#print axioms periodic_deform
#print axioms deform_stays
#print axioms stays
#print axioms approach
end ADM.Slice.LocalAction.Torus
