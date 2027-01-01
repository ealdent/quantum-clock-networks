import GowdyVolumeRunTrackCompare

/-! # Strong corrected packets and uniform control over all Borel events -/
noncomputable section
namespace ADM.Gowdy.VolumeRunTrack
open Filter Set History VolumeProp VolumeChannel VolumeFlow MeasureTheory
open ArealFourier (fourier)
open ArealWindow (law event)
open Weyl (phase)
open VolumeSubtract (scalar run)
open VolumeSequence (encode above window)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

section Single
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Model E) {v : E} (hv : ‖v‖ = 1) (s t d q r : ℝ) (f : Weyl.H)
  {S : Set ℝ}

include hv

theorem corrected_law (hS : MeasurableSet S) :
    law (fourier (corrected A v s t d q r f)) S =
      law (Weyl.fourier f) ((fun p => p+(d-r+3/4*t)) ⁻¹' S) := by
  rw [← target_law A hv s t (d-r) f hS,corrected,ArealWindow.law_apply hS,ArealWindow.law_apply hS,
    map_smul,map_smul,norm_smul,Weyl.phase_norm,one_mul]

theorem law_bound (hS : MeasurableSet S) :
    |(law (fourier (run (-q) (evolved A v s t f))) S).toReal -
      (law (Weyl.fourier f) ((fun p => p+(d-r+3/4*t)) ⁻¹' S)).toReal| ≤
      2 * ‖f‖ * ‖run (-q) (evolved A v s t f) - corrected A v s t d q r f‖ := by
  have hg := law_gap hS (run (-q) (evolved A v s t f)) (corrected A v s t d q r f)
  have he : ‖evolved A v s t f‖ = ‖f‖ := by
    rw [evolved,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
      ArealFourier.tensor_norm,hv,mul_one]
  have hc : ‖corrected A v s t d q r f‖ = ‖f‖ := by
    rw [corrected,norm_smul,Weyl.phase_norm,one_mul,LinearIsometryEquiv.norm_map,
      target_norm,hv,mul_one]
  rw [corrected_law A hv _ _ _ _ _ _ hS,LinearIsometryEquiv.norm_map,he,hc,← two_mul] at hg
  exact hg

end Single

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s q : ℕ → ℝ} {r : ℝ}

variable {t d : ℕ → ℝ}

theorem packet (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (ht : Tracks A v s t d) (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r))
    (f : Weyl.H) :
    Tendsto (fun n => ‖run (-(q n)) (evolved (A n) (v n) (s n) (t n) f) -
      corrected (A n) (v n) (s n) (t n) (d n) (q n) r f‖) atTop (𝓝 0) := by
  have hu (n : ℕ) : ‖U (A n) (s n) 0 (t n) (v n)‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (hv n)
  have h := (ht.evolved hv f).add ((scalar_tracks hu hs hq).packet hu f)
  rw [zero_add] at h
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => error_bound (A n) (v n) (s n) (t n) (d n) (q n) r f) h

theorem uniform_law (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (ht : Tracks A v s t d) (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r))
    (g : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set ℝ, MeasurableSet S →
      |(law (fourier (run (-(q n)) ((history (A n)).U 0 (t n)
        (encode (s n) (v n) g)))) S).toReal -
      (law g ((fun p => p+(d n-r+3/4*t n)) ⁻¹' S)).toReal| < ε := by
  have h := (packet hv hs ht hq (Weyl.fourier.symm g)).const_mul (2*‖Weyl.fourier.symm g‖)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with n hn S hS
  have hh := (law_bound (A n) (hv n) (s n) (t n) (d n) (q n) r
    (Weyl.fourier.symm g) hS).trans_lt hn
  rw [LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh

#print axioms corrected_law
#print axioms law_bound
#print axioms packet
#print axioms uniform_law
end ADM.Gowdy.VolumeRunTrack
