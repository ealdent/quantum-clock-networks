import GowdyVolumeCutTrackBase
import GowdyVolumeChannelUniform

/-! # Scalar subtractions transport strong phase tracking in both directions -/
noncomputable section
namespace ADM.Gowdy.VolumeCutTrack
open Filter Set VolumeProp VolumeChannel VolumeSubtract
open Weyl (phase)
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ}
  (D : ∀ n, Cut (A n))

private theorem transfer_iff {x y : ℕ → ℝ}
    (h : Tendsto (fun n => |x n - y n|) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto y atTop (𝓝 0) := by
  have h' : Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr h
  constructor
  · intro hx
    simpa only [sub_sub_cancel,sub_zero] using hx.sub h'
  · intro hy
    simpa only [sub_add_cancel,zero_add] using h'.add hy

/-- Tracking along any moving observation sequence. The candidate scalar
corrections only have to be bounded along that sequence. -/
theorem tracks_iff {t d f : ℕ → ℝ} {H : ℝ} (hv : ∀ n, ‖v n‖ = 1)
    (hs : Tendsto s atTop atTop) (hb : ∀ n, |f n| ≤ H)
    (hu : Tendsto (fun n => |(D n).action 0 (t n) / (s n)^2 - f n|) atTop (𝓝 0)) :
    Tracks (fun n => (D n).model) v s t (d - f) ↔ Tracks A v s t d := by
  unfold Tracks
  apply forall_congr'
  intro p
  apply transfer_iff
  have h := (hu.const_mul (2*|p|)).add
    (((tendsto_const_nhds (x := 2*|p|^2)).div_atTop hs).mul_const H)
  simp only [mul_zero,zero_mul,zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ h
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop (-2*p))] with n hn hp
  exact bound (D n) (hv n) hn (by linarith) (hb n) (t n) (d n)

/-- At one fixed time only convergence at that time is required. -/
theorem at_time_iff {b d f : ℝ} (hv : ∀ n, ‖v n‖ = 1)
    (hs : Tendsto s atTop atTop)
    (hu : Tendsto (fun n => (D n).action 0 b / (s n)^2) atTop (𝓝 f)) :
    Tracks (fun n => (D n).model) v s (fun _ => b) (fun _ => d-f) ↔
      Tracks A v s (fun _ => b) (fun _ => d) := by
  apply tracks_iff D (t := fun _ => b) (d := fun _ => d) (f := fun _ => f)
    hv hs (H := |f|) (fun _ => le_rfl)
  simpa only [sub_self,abs_zero] using (hu.sub_const f).abs

variable {d f : ℝ → ℝ} {I : Set ℝ}

/-- Uniform convergence on a compact test set already implies continuity
there of the limit of the scaled actions. -/
theorem tracksOn_iff (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hi : IsCompact I)
    (hu : TendstoUniformlyOn (fun n b => (D n).action 0 b / (s n)^2) f atTop I) :
    TracksOn (fun n => (D n).model) v s (d - f) I ↔ TracksOn A v s d I := by
  have hc : ContinuousOn f I := hu.continuousOn (Eventually.of_forall fun n => by
    have hh : Continuous ((D n).action 0) := continuous_iff_continuousAt.mpr
      fun b => ((D n).action_deriv 0 b).continuousAt
    exact (hh.div_const ((s n)^2)).continuousOn)
  obtain ⟨H,hH⟩ := hi.exists_bound_of_continuousOn hc
  unfold TracksOn
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  refine tracks_iff D (t := t) (d := d ∘ t) (f := f ∘ t) hv hs (H := H)
    (fun n => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hH (t n) (ht n)) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_abs,abs_sub_comm,Function.comp_apply] using
    hn (t n) (ht n)

/-- Transfer using only local uniform convergence on the specified compact set. -/
theorem tracksOn_of_local (ht : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1)
    (hs : Tendsto s atTop atTop) (hi : IsCompact I)
    (hu : TendstoLocallyUniformlyOn (fun n b => (D n).action 0 b / (s n)^2) f atTop I) :
    TracksOn (fun n => (D n).model) v s (d - f) I :=
  (tracksOn_iff D hv hs hi
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hi).mp hu)).mpr ht

/-- With a locally uniform scaled action, the cut shifts the tracked displacement
by minus its limit. The linear drift in the volume law is unchanged. -/
theorem tracksOn (ht : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1)
    (hs : Tendsto s atTop atTop)
    (hu : TendstoLocallyUniformly (fun n b => (D n).action 0 b / (s n)^2) f atTop)
    (hi : IsCompact I) :
    TracksOn (fun n => (D n).model) v s (d - f) I :=
  (tracksOn_iff D hv hs hi (tendstoLocallyUniformly_iff_forall_isCompact.mp hu I hi)).mpr ht

#print axioms tracks_iff
#print axioms at_time_iff
#print axioms tracksOn_iff
#print axioms tracksOn_of_local
#print axioms tracksOn

end ADM.Gowdy.VolumeCutTrack
