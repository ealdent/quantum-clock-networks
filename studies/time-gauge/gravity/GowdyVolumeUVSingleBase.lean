import GowdyVolumeUVTurn
import GowdyVolumeUVInfer

/-! # Select a band packet with room for a turn on either side -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}
open Set
variable {B C c l u d : ℝ}

theorem subband (hlu : l < u) :
    ∃ r s d : ℝ, r < s ∧ 0 < d ∧ ∀ k ∈ Icc r s, k ∈ Icc l u ∧ d ≤ |k| := by
  by_cases hu : 0 < u
  · obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hlu hu)
    refine ⟨r,u,r,hr',(le_max_right _ _).trans_lt hr,?_⟩
    intro k hk
    exact ⟨⟨(le_max_left _ _).trans (hr.le.trans hk.1),hk.2⟩,hk.1.trans (le_abs_self _)⟩
  · obtain ⟨s,hs,hs'⟩ := exists_between hlu
    refine ⟨l,s,-s,hs,neg_pos.mpr (hs'.trans_le (le_of_not_gt hu)),?_⟩
    intro k hk
    exact ⟨⟨hk.1,hk.2.trans hs'.le⟩,(neg_le_neg hk.2).trans (neg_le_abs _)⟩

theorem prepared_band (hlu : l < u) (c : ℝ) :
    ∃ (f : Weyl.H) (d : ℝ), ‖f‖ = 1 ∧
      (∀ᵐ k : ℝ, k ∉ Icc l u → f k = 0) ∧ 0 < d ∧
      (∀ᵐ k : ℝ, |k| < d → f k = 0) ∧ 0 < ‖Weyl.integralF f c‖^2 ∧
      0 < cdf (tensor f Ω) c ∧ cdf (tensor f Ω) c < 1 := by
  obtain ⟨r,s,d,hrs,hd,hsub⟩ := subband hlu
  obtain ⟨f,hf,hs,q,hq,he⟩ := VolumeUVDensity.prescribed vacuum_unit hrs c
  have hp := he.unique (VolumeUVDensity.derivative vacuum_unit (on_band hs) c)
  have hu (t : ℝ) : cdf (tensor f Ω) t ≤ 1 := by
    have hb := ArealWindow.event_le (measurableSet_Iic (a := t)) (fourier (tensor f Ω))
    rw [fourier.norm_map,tensor_norm,hf,vacuum_unit,one_mul] at hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (one_pow _)
  refine ⟨f,d,hf,?_,hd,?_,hp ▸ hq,?_,?_⟩
  · filter_upwards [hs] with k hk hn using hk (fun h => hn (hsub k h).1)
  · filter_upwards [hs] with k hk hn using hk (fun h => hn.not_ge (hsub k h).2)
  · by_contra! hz
    have hm : IsLocalMin (cdf (tensor f Ω)) c :=
      Eventually.of_forall fun _ => hz.trans (sq_nonneg _)
    exact hq.ne' (hm.hasDerivAt_eq_zero he)
  · by_contra! hz
    have hm : IsLocalMax (cdf (tensor f Ω)) c :=
      Eventually.of_forall fun t => (hu t).trans hz
    exact hq.ne' (hm.hasDerivAt_eq_zero he)

#print axioms subband
#print axioms prepared_band

end ADM.Gowdy.VolumeUV
