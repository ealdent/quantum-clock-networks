import TorusSaturationRadial
import TorusClipContinuous

/-! # From separate radial limits to the norm topology of the weakened state -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Saturation
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s a : ℝ} {X : Type} {F : Filter X}

theorem of_entries {f : X → State} {v : State} (hf : ∀ y, f y ∈ compactSet s a)
    (hv : v ∈ compactSet s a)
    (h : Tendsto (fun y => entries (f y)) F (𝓝 (entries v))) :
    Tendsto f F (𝓝 v) := by
  haveI : CompactSpace (compactSet s a) := isCompact_iff_compactSpace.mp (compact s a)
  have hi := (entries_continuous.comp
    (continuous_subtype_val (p:=(· ∈ compactSet s a)))).isClosedEmbedding
    (entries_injective.comp Subtype.val_injective)
  have ht : Tendsto (fun y => (⟨f y,hf y⟩ : compactSet s a)) F (𝓝 ⟨v,hv⟩) :=
    hi.isEmbedding.tendsto_nhds_iff.mpr h
  exact continuous_subtype_val.continuousAt.tendsto.comp ht

theorem check_limit (ha : 0 < a) {t : X → ℝ} (ht : Tendsto t F atTop)
    {f : X → Slots} {v : Slots} (hf : Tendsto f F (𝓝 v))
    (Q : Site → ℝ) (e : Site → Plane) (hq : ∀ i, (Q i)^2 = 1)
    (he : ∀ i, sqLength (e i) = 1)
    (hh : ∀ i, 0 < v.1 i) (hw : ∀ i, ∃ k > (0:ℝ), v.2 i = k • (Q i • e i)) :
    Tendsto (fun y => check ha (t y • f y)) F
      (𝓝 (check ha (fun _ => a/2,fun i => (a/2 * Q i) • e i))) := by
  rw [nhds_prod_eq] at hf
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    (tendsto_pi_nhds.mpr fun i => ?_)
  · exact single_limit ha (hh i) ht ((tendsto_pi_nhds.mp hf.fst) i)
  let j := site i
  obtain ⟨k,hk,heq⟩ := hw j
  have hm : Tendsto (fun y => (f y).2 j) F (𝓝 (k • (Q j • e j))) := by
    rw [← heq]
    exact tendsto_pi_nhds.mp hf.snd j
  have hu : sqLength (Q j • e j) = 1 := by rw [length_scale,hq,he,one_mul]
  have hl := (pair_limit ha hk ht hu hm i.2.2).div_const (loss i)
  rw [smul_smul] at hl
  exact hl

theorem slot_limit (ha : 0 < a) (raw : Labels → Slots) (hc : Continuous raw) (z : Labels)
    (hscale : ∀ t : ℝ, ∀ y : Labels, raw (t • y) = t • raw y)
    (Q : Site → ℝ) (e : Site → Plane) (hq : ∀ i, (Q i)^2 = 1)
    (he : ∀ i, sqLength (e i) = 1)
    (hh : ∀ i, 0 < (raw z).1 i)
    (hw : ∀ i, ∃ k > (0:ℝ), (raw z).2 i = k • (Q i • e i)) :
    Tendsto (fun w : ℝ × Labels => check ha (raw (w.1 • w.2))) (atTop ×ˢ 𝓝 z)
      (𝓝 (check ha (fun _ => a/2,fun i => (a/2 * Q i) • e i))) := by
  simp_rw [hscale]
  exact check_limit ha tendsto_fst ((hc.tendsto _).comp tendsto_snd) Q e hq he hh hw

#print axioms of_entries
#print axioms check_limit
#print axioms slot_limit

end ADM.Quantum.TorusAtlas.Clip.Saturation
