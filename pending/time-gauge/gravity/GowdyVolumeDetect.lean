import GowdyVolumeDetectAnnulus
import GowdyVolumeDetectSmall

/-! # A single momentum translation detects bounded relative action

The translation depends on the packet family and the chosen action
bound. Once fixed, its commutation defect tends to zero exactly when
the actions tend to zero. The converse lower bound requires tightness
in both variables, while continuity at zero uses only position
tightness. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetect
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run run_ae)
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

theorem test_iff (hM : 0 < M) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ι → ℝ, (∀ᶠ i in u, |t i| ≤ M) →
      (Tendsto (fun i => ‖shift p (run (t i) (X i)) - run (t i) (shift p (X i))‖)
        u (𝓝 0) ↔ Tendsto t u (𝓝 0)) := by
  obtain ⟨p,C,hp',hC,hg⟩ := uniform hM hn hp hk
  refine ⟨p,hp',fun t ht => ⟨?_,fun h =>
    vanishing_shift (hn.mono (fun _ h => h.le)) hp h (fun _ => p)⟩⟩
  intro h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg,ht,h.eventually_lt_const (mul_pos hC hε)] with i hi hm hs
  rw [Real.dist_eq,sub_zero]
  exact (mul_lt_mul_iff_right₀ hC).mp (lt_of_le_of_lt (hi (t i) hm) hs)

theorem detect_limit {L : ℝ} (hL : L ≠ 0) (ht : Tendsto t u (𝓝 L))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hp : TightPosition u X) (hk : ScaleTight u X) :
    ∃ p d : ℝ, 0 < p ∧ 0 < d ∧ ∀ᶠ i in u,
      d ≤ ‖shift p (run (t i) (X i)) - run (t i) (shift p (X i))‖ := by
  have hl := abs_pos.mpr hL
  obtain ⟨p,C,hp',hC,hg⟩ := uniform (show 0 < |L|+1 by positivity) hn hp hk
  refine ⟨p,C * (|L|/2),hp',mul_pos hC (half_pos hl),?_⟩
  filter_upwards [hg,ht.abs.eventually_const_lt (half_lt_self hl),
    ht.abs.eventually_lt_const (lt_add_one |L|)] with i hi ha hb
  exact (mul_le_mul_of_nonneg_left ha.le hC.le).trans (hi (t i) hb.le)

#print axioms test_iff
#print axioms detect_limit

end ADM.Gowdy.VolumeDetect
