import GowdyVolumeLimitLaw

/-! # Uniform convergence over all thresholds for bounded reference-clock readings -/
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

theorem near (hf : Profile D f) (hg : Profile D g) (p : Plane)
    (h : (f p < ε ∧ g p < ε) ∨ (1-f p < ε ∧ 1-g p < ε)) :
    dist (f p) (g p) < ε := by
  obtain ⟨hl,hr⟩ := hf.prob p
  obtain ⟨gl,gr⟩ := hg.prob p
  rw [Real.dist_eq,abs_lt]
  rcases h with h|h <;> constructor <;> linarith only [hl,hr,gl,gr,h.1,h.2]

theorem strips (hD : 0 ≤ D) (hf : ∀ n, Profile D (F n)) (hg : Profile D g)
    (hu : TendstoLocallyUniformly F g atTop) (hh : 0 ≤ h) :
    TendstoUniformlyOn F g atTop {p : Plane | |p.1| ≤ h ∨ |p.2| ≤ h} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨L,_,hL⟩ := volume_window hD hh hε
  obtain ⟨M,_,hM⟩ := area_window (D := D) hh hε
  have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp hu
    (Icc (-h) h ×ˢ Icc (-L) L) (isCompact_Icc.prod isCompact_Icc)
  have h₂ := tendstoLocallyUniformly_iff_forall_isCompact.mp hu
    (Icc (-M) M ×ˢ Icc (-h) h) (isCompact_Icc.prod isCompact_Icc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ _ hε,
    Metric.tendstoUniformlyOn_iff.mp h₂ _ hε] with n hn hm p hp
  rcases hp with hp|hp
  · rcases lt_or_ge p.2 (-L) with h|h
    · exact near hg (hf n) p (.inl ⟨(hL g hg p hp).1 h.le,(hL _ (hf n) p hp).1 h.le⟩)
    rcases le_or_gt p.2 L with h'|h'
    · exact hn p ⟨abs_le.mp hp,h,h'⟩
    exact near hg (hf n) p (.inr ⟨(hL g hg p hp).2 h'.le,(hL _ (hf n) p hp).2 h'.le⟩)
  · rcases lt_or_ge p.1 (-M) with h|h
    · exact near hg (hf n) p (.inr ⟨(hM g hg p hp).1 h.le,(hM _ (hf n) p hp).1 h.le⟩)
    rcases le_or_gt p.1 M with h'|h'
    · exact hm p ⟨⟨h,h'⟩,abs_le.mp hp⟩
    exact near hg (hf n) p (.inl ⟨(hM g hg p hp).2 h'.le,(hM _ (hf n) p hp).2 h'.le⟩)

#print axioms near
#print axioms strips

end ADM.Gowdy.VolumeLimit
