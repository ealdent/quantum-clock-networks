import GowdyVolumeLimitTails

/-! # Uniform tightness in either reading -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

theorem volume_window (hD : 0 ≤ D) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ f, Profile D f → ∀ p : Plane, |p.1| ≤ h →
      (p.2 ≤ -L → f p < ε) ∧ (L ≤ p.2 → 1-f p < ε) := by
  obtain ⟨L,hL,ht⟩ := tails hD hh hε
  refine ⟨L,hL,fun f hf p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  have hg := ht f hf
  constructor
  · intro hl
    refine (hf.cone h₁ (show p.2 ≤ -L+3/4*(p.1 - -h) by linarith only [hl,h₁])).trans_lt ?_
    linarith only [hg,(hf.prob (h,L)).2]
  · intro hl
    have hc := hf.cone h₂ (show L ≤ p.2+3/4*(h - p.1) by linarith only [h₂,hl])
    exact (sub_le_sub le_rfl hc).trans_lt (by linarith only [hg,(hf.prob (-h,-L)).1])

theorem area_window (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ f, Profile D f → ∀ p : Plane, |p.2| ≤ h →
      (p.1 ≤ -L → 1-f p < ε) ∧ (L ≤ p.1 → f p < ε) := by
  obtain ⟨r,hr,ht⟩ := seed_small hε
  refine ⟨2*(h+r),by positivity,fun f hf p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  have hu := ht
  rw [← hf.initial r,← hf.initial (-r)] at hu
  constructor
  · intro hl
    have hc := hf.cone (show p.1 ≤ 0 by linarith) (show r ≤ p.2+3/4*(0-p.1) by linarith)
    exact (sub_le_sub le_rfl hc).trans_lt (by linarith only [hu,(hf.prob (0,-r)).1])
  · intro hl
    refine (hf.cone (show 0 ≤ p.1 by linarith) (show p.2 ≤ -r+3/4*(p.1-0) by linarith)).trans_lt ?_
    linarith only [hu,(hf.prob (0,r)).2]

#print axioms volume_window
#print axioms area_window

end ADM.Gowdy.VolumeLimit
