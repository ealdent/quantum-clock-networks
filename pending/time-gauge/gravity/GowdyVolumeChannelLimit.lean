import GowdyVolumeChannelBase

/-! # Strong convergence from pointwise phase tracking

The spaces and the carrier, time and displacement may vary throughout
the sequence. Dominated convergence only uses scalar norm densities. -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]

/-- Full fibre vectors follow their carrier up to a linear phase. -/
def Tracks (A : ∀ n, Model (E n)) (v : ∀ n, E n) (s t d : ℕ → ℝ) : Prop :=
  ∀ p : ℝ, Tendsto (fun n =>
    ‖U (A n) (s n+p) 0 (t n) (v n) - phase (p*d n) • U (A n) (s n) 0 (t n) (v n)‖)
      atTop (𝓝 0)

variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s t d : ℕ → ℝ}

theorem Tracks.packet (ht : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1) (f : Weyl.H) :
    Tendsto (fun n => ‖output (A n) (v n) (s n) (t n) f -
      target (A n) (v n) (s n) (t n) (d n) f‖) atTop (𝓝 0) := by
  let z : ∀ n, Kin (E n) := fun n => output (A n) (v n) (s n) (t n) f -
    target (A n) (v n) (s n) (t n) (d n) f
  have hsq : Tendsto (fun n => ∫ p : ℝ, ‖z n p‖^2) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n p => ‖z n p‖^2)
      (f := fun _ => (0:ℝ)) (fun p : ℝ => ‖f p‖^2 * 4) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (z n)).1).mp
        (Lp.memLp (z n))).aestronglyMeasurable
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp
        (Lp.memLp f)).mul_const _
    · filter_upwards [distance_ae (A n) (v n) (s n) (t n) (d n) f] with p hp
      unfold z
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hp,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
      rw [norm_smul,Weyl.phase_norm,LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map,hv n]
      norm_num
    · filter_upwards [ae_all_iff.mpr fun n =>
        distance_ae (A n) (v n) (s n) (t n) (d n) f] with p hp
      simp only [z,hp]
      simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        ((ht p).const_mul ‖f p‖).pow 2
  have hn (n : ℕ) : (∫ p : ℝ, ‖z n p‖^2) = ‖z n‖^2 := by
    simpa only [ArealWindow.event_univ,setIntegral_univ] using
      (ArealWindow.event_norm_sq MeasurableSet.univ (z n)).symm
  simp only [hn,integral_zero] at hsq
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

theorem Tracks.evolved (ht : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1) (f : Weyl.H) :
    Tendsto (fun n => ‖evolved (A n) (v n) (s n) (t n) f -
      shift (s n) (target (A n) (v n) (s n) (t n) (d n) f)‖) atTop (𝓝 0) := by
  simpa only [restore] using ht.packet hv f

#print axioms Tracks
#print axioms Tracks.packet
#print axioms Tracks.evolved

end ADM.Gowdy.VolumeChannel
