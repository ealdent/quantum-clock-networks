import GowdyVolumeDetectLawFinite

/-! # Identification of the relative action from the volume law

On unit packets tight in both position and momentum, agreement of
the half-line probabilities at each fixed threshold is equivalent
to vanishing relative action. No action bound or tightness of the
second family is assumed. In the reverse direction the error tends
to zero uniformly over all thresholds. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetectLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run mass mass_antitone run_zero run_cancel)
open ArealFourier (fourier)
open ArealWindow (event_ae event_inner event_le event_idem)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {M : ℝ}

theorem necessary (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X)
    (hm : ∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass c (X i)) u (𝓝 0)) :
    Tendsto t u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,δ,hδ,ht⟩ := finite_thresholds hn hp hk hε
  have hg : ∀ᶠ i in u, ∀ c ∈ D,
      |mass c (run (t i) (X i)) - mass c (X i)| < δ := by
    refine (eventually_all_finset D).mpr fun c _ => ?_
    exact (hm c).abs.eventually_lt_const (by rwa [abs_zero])
  filter_upwards [ht,hg] with i hi hg'
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := hi (t i) h
  exact hc'.not_gt (hg' c hc)

theorem uniform (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : TightPosition u X)
    (ht : Tendsto t u (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ c : ℝ, |mass c (run (t i) (X i)) - mass c (X i)| < ε := by
  filter_upwards [hn,(VolumeDetect.vanishing hn hp ht).eventually_lt_const
    (half_pos hε)] with i hi hs c
  have hu : ‖run (t i) (X i)‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  exact (mass_control hu hi c).trans_lt (by linarith only [hs])

theorem law_iff (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hp : TightPosition u X) (hk : ScaleTight u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass c (X i)) u (𝓝 0)) ↔
    Tendsto t u (𝓝 0) := by
  refine ⟨necessary hn hp hk,fun ht c => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [uniform (hn.mono fun _ h => h.le) hp ht hε] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi c

theorem relative_iff (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u (fun i => run (s i) (X i))) (hk : ScaleTight u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i)) - mass c (run (s i) (X i)))
      u (𝓝 0)) ↔ Tendsto (fun i => t i - s i) u (𝓝 0) := by
  have hn' : ∀ᶠ i in u, ‖run (s i) (X i)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hn
  simpa only [← VolumeSubtract.run_add,sub_add_cancel] using
    law_iff (t := fun i => t i - s i) hn' hp ((VolumeTight.scale_iff s).mpr hk)

#print axioms necessary
#print axioms uniform
#print axioms law_iff
#print axioms relative_iff

end ADM.Gowdy.VolumeDetectLaw
