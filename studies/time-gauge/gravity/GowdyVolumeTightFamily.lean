import GowdyVolumeTightNarrow
import GowdyVolumeTightShift

/-! # Uniform tightness for bounded reciprocal action

One pair of thresholds works for the whole bounded interval of phase
parameters. Tightness in the position variable alone controls the
singularity of the reciprocal phase. Momentum tails are unchanged for
arbitrary parameters. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {t : ι → ℝ} {M d ε : ℝ}

theorem TightPosition.uniform (hp : TightPosition u X) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (M : ℝ) (hε : 0 < ε) : ∃ l r : ℝ, ∀ᶠ i in u, ∀ s : ℝ,
      (-M ≤ s → ‖left l (fourier (run s (X i)))‖^2 < ε) ∧
      (s ≤ M → ‖right r (fourier (run s (X i)))‖^2 < ε) := by
  obtain ⟨d,hd,hm⟩ := hp.near_zero hn (show 0 < ε/12 by positivity)
  obtain ⟨l,hl⟩ := hp.1 (ε/3) (by positivity)
  obtain ⟨r,hr⟩ := hp.2 (ε/3) (by positivity)
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hM : M ≤ B := le_max_left _ _
  let D := (B*budget d+1)/(ε/3)
  have hD : 0 < D := by
    have := budget_pos d
    unfold D
    positivity
  have hc : B*budget d/D ≤ ε/3 := by
    rw [div_le_iff₀ hD,show ε/3 * D = B*budget d + 1 from
      mul_div_cancel₀ _ (by positivity)]
    linarith
  refine ⟨l-D,r+D,?_⟩
  filter_upwards [hn,hm,hl,hr] with i hi hd' hl' hr' s
  constructor
  · intro hs
    have h := lower_bound hB ((neg_le_neg hM).trans hs) (sub_lt_self l hD) hd hi
    rw [sub_sub_cancel] at h
    linarith only [h,hc,hl',hd']
  · intro hs
    have h := upper_bound hB (hs.trans hM) (lt_add_of_pos_right r hD) hd hi
    rw [add_sub_cancel_left] at h
    linarith only [h,hc,hr',hd']

theorem TightPosition.run_lower (hp : TightPosition u X) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (ht : ∀ᶠ i in u, -M ≤ t i) :
    LowerPosition u (fun i => run (t i) (X i)) := by
  intro e he
  obtain ⟨l,_,hl⟩ := hp.uniform hn M he
  refine ⟨l,?_⟩
  filter_upwards [hl,ht] with i h hs
  exact (h (t i)).1 hs

theorem TightPosition.run_upper (hp : TightPosition u X) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (ht : ∀ᶠ i in u, t i ≤ M) :
    UpperPosition u (fun i => run (t i) (X i)) := by
  intro e he
  obtain ⟨_,r,hr⟩ := hp.uniform hn M he
  refine ⟨r,?_⟩
  filter_upwards [hr,ht] with i h hs
  exact (h (t i)).2 hs

theorem TightPosition.run_of_bounded (hp : TightPosition u X) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (ht : ∀ᶠ i in u, |t i| ≤ M) :
    TightPosition u (fun i => run (t i) (X i)) :=
  ⟨hp.run_lower hn (ht.mono (fun _ h => (abs_le.mp h).1)),
    hp.run_upper hn (ht.mono (fun _ h => (abs_le.mp h).2))⟩

theorem run_iff (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (ht : ∀ᶠ i in u, |t i| ≤ M) :
    TightPosition u (fun i => run (t i) (X i)) ↔ TightPosition u X := by
  refine ⟨fun hp => ?_,fun hp => hp.run_of_bounded hn ht⟩
  have hy : ∀ᶠ i in u, ‖run (t i) (X i)‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hn
  have hs : ∀ᶠ i in u, |-t i| ≤ M := by simpa only [abs_neg] using ht
  simpa only [VolumeSubtract.run_cancel] using
    hp.run_of_bounded (t := fun i => -t i) hy hs

theorem scale_iff (t : ι → ℝ) : ScaleTight u (fun i => run (t i) (X i)) ↔ ScaleTight u X := by
  simp only [ScaleTight,scale_error]

#print axioms TightPosition.uniform
#print axioms TightPosition.run_lower
#print axioms TightPosition.run_upper
#print axioms TightPosition.run_of_bounded
#print axioms run_iff
#print axioms scale_iff

end ADM.Gowdy.VolumeTight
