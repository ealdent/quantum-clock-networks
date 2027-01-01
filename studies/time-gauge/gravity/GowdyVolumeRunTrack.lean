import GowdyVolumeRunTrackLaw

/-! # Limiting position probabilities after arbitrary reciprocal phases

At a fixed log area the correction subtracts its limiting scaled
coefficient from the tracked displacement. The free drift is unchanged.
This calculation imposes no positivity condition on the correction.
-/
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

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s q : ℕ → ℝ} {r : ℝ}

variable {t d : ℝ}

theorem quadratic (hs : Tendsto s atTop atTop) (r : ℝ) :
    Tendsto (fun n => (r * (s n)^2) / (s n)^2) atTop (𝓝 r) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  exact (mul_div_cancel_right₀ r (sq_pos_of_pos hn).ne').symm

theorem event_limit (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (ht : Tracks A v s (fun _ => t) (fun _ => d))
    (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r))
    (g : Weyl.H) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n => ‖event hS (fourier (run (-(q n)) ((history (A n)).U 0 t
      (encode (s n) (v n) g))))‖^2) atTop
      (𝓝 (law g (window (fun _ => d-r) ⟨t,S,hS⟩)).toReal) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_law hv hs ht hq g hε] with n hn
  have hh := hn S hS
  rw [ArealWindow.law_apply hS,ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  rw [Real.dist_eq]
  exact hh

theorem probability_of_scaled (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (ht : Tracks A v s (fun _ => t) (fun _ => d))
    (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r))
    (g : Weyl.H) (c : ℝ) :
    Tendsto (fun n => ‖right c (fourier (run (-(q n))
      ((history (A n)).U 0 t (encode (s n) (v n) g))))‖^2) atTop
      (𝓝 (law g (window (fun _ => d-r) (above t c))).toReal) :=
  event_limit hv hs ht hq g (measurableSet_Ioi (a:=c))

theorem probability (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (ht : Tracks A v s (fun _ => t) (fun _ => d)) (r : ℝ) (g : Weyl.H) (c : ℝ) :
    Tendsto (fun n => ‖right c (fourier (run (-(r * (s n)^2))
      ((history (A n)).U 0 t (encode (s n) (v n) g))))‖^2) atTop
      (𝓝 (law g (window (fun _ => d-r) (above t c))).toReal) :=
  probability_of_scaled (q:=fun n => r * (s n)^2) hv hs ht (quadratic hs r) g c

#print axioms quadratic
#print axioms event_limit
#print axioms probability_of_scaled
#print axioms probability
end ADM.Gowdy.VolumeRunTrack
