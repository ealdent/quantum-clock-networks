import SliceAdmissibleTorusBase

/-! # The torus supplies uniform first-jet room and short deformation lines -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

theorem jet_continuous (ha : ContDiff ℝ ∞ A) : Continuous (jet A) :=
  ha.continuous.prodMk (contDiff_infty_iff_fderiv.mp ha).2.continuous

/-- The patch condition descends to the torus for every fixed increment. -/
theorem patch_of_box (hper : Periodic F δ) (ha : Equivariant δ A) (Y : Jet)
    (hb : ∀ x ∈ slopeBox, jet A x + Y ∈ Multi.common F) :
    ∀ x, jet A x + Y ∈ Multi.common F := by
  refine of_box (P:=fun x => jet A x + Y ∈ Multi.common F) ?_ hb
  intro i x
  change (jet A (x + step i) + Y ∈ Multi.common F) = (jet A x + Y ∈ Multi.common F)
  rw [ha.jet_shift,add_right_comm _ (δ i,0)]
  exact propext (hper.patch i _)

/-- The surface need not have bounded image on the covering space. -/
theorem margin_of_open (ho : IsOpen (Multi.common F)) (hper : Periodic F δ)
    (ha : A ∈ U F δ) : Ripple.Margin F A := by
  have ht : ∀ᶠ Y in 𝓝 (0 : Jet), ∀ x ∈ slopeBox, jet A x + Y ∈ Multi.common F := by
    apply (show IsCompact slopeBox from isCompact_Icc).eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun u : Jet × X => jet A u.2 + u.1) :=
      ((jet_continuous ha.1).comp continuous_snd).add continuous_fst
    exact (hc.tendsto (0,x)).eventually
      (ho.eventually_mem (by simpa only [add_zero] using ha.2.2 x))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r,hr,fun x Y hY => patch_of_box hper ha.2.1 Y
    (h (show Y ∈ Metric.ball (0:Jet) r by simpa using hY)) x⟩

theorem margin [TopologicalSpace Ω] (H : SmoothFamily F) (hper : Periodic F δ)
    (ha : A ∈ U F δ) : Ripple.Margin F A := margin_of_open H.open_common hper ha

theorem periodic_jet (hp : periodic B) : periodic (jet B) := by
  have he : Equivariant (fun _ => 0) B := fun i x => (hp i x).trans (add_zero _).symm
  intro i x
  exact (he.jet_shift i x).trans (add_zero _)

theorem bounded_jet (hb : ContDiff ℝ ∞ B) (hp : periodic B) :
    ∃ K : ℝ, ∀ p, ‖jet B p‖ ≤ K := by
  obtain ⟨K,hK⟩ := (show IsCompact slopeBox from isCompact_Icc).exists_bound_of_continuousOn
    (jet_continuous hb).continuousOn
  refine ⟨K,of_box (P:=fun p => ‖jet B p‖ ≤ K) ?_ hK⟩
  intro i p
  exact congrArg (fun z : Jet => ‖z‖ ≤ K) (periodic_jet hp i p)

/-- Every smooth periodic perturbation admits a two-sided line in the same class. -/
theorem line_stays (ha : A ∈ U F δ) (hm : Ripple.Margin F A)
    (hb : ContDiff ℝ ∞ B) (hp : periodic B) : ∀ᶠ t in 𝓝 (0:ℝ), line A B t ∈ U F δ := by
  obtain ⟨r,hr,h⟩ := hm
  obtain ⟨K,hK⟩ := bounded_jet hb hp
  have hc : Continuous (fun t : ℝ => ‖t‖ * K) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hr))] with t ht
  refine mem_of_change ha (ha.1.add (contDiff_const.smul hb)) ?_ ?_
  · rw [line,add_sub_cancel_left]
    exact fun i x => congrArg (fun y : V => t • y) (hp i x)
  · intro p
    rw [Deformation.jet_line (ha.1.differentiable (by simp) p) (hb.differentiable (by simp) p)]
    exact h p _ ((norm_smul_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hK p) (norm_nonneg t)).trans_lt ht))

#print axioms patch_of_box
#print axioms margin
#print axioms bounded_jet
#print axioms line_stays
end ADM.Slice.LocalAction.Torus
