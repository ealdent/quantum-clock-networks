import GowdyVolumeUVRunPull

/-! # Escape under the reciprocal phase exp(−i q/k)

Positive action sends the whole packet to the right of every fixed volume
threshold. Negative action sends it to the left. This holds for arbitrary
Hilbert-valued L² inputs, including norm-converging families.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVRun
open History (Kin)
open Filter MeasureTheory
open VolumeSubtract (run mass run_zero run_cancel run_add mass_antitone mass_le)
open VolumeFlow (left right left_tail right_tail)
open VolumeDetectLaw (half half_sq half_gap half_idem half_sub)
open VolumeTight (TightPosition)
open ArealFourier (fourier)
open scoped Topology
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x y : Kin E} {c : ℝ} {u : Filter ℝ}

theorem pull_bound (c t : ℝ) (x y : Kin E) :
    dist (pull c t x) (pull c t y) ≤ dist x y := by
  rw [pull,pull,(run (-t)).isometry.dist_eq,dist_eq_norm,← VolumeDetectLaw.half_sub,
    ← map_sub,half,LinearIsometryEquiv.norm_map]
  refine (ArealWindow.event_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,dist_eq_norm]

variable {ι : Type*} {l : Filter ι} {q : ι → ℝ} {f : ι → Kin E}

private theorem moving_input (c : ℝ) (hf : Tendsto f l (𝓝 x))
    (hp : Tendsto (fun i => pull c (q i) x) l (𝓝 y)) :
    Tendsto (fun i => pull c (q i) (f i)) l (𝓝 y) := by
  refine hp.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp hf)
  exact fun i => (pull_bound c (q i) x (f i)).trans_eq (dist_comm _ _)

theorem escape_along (hf : Tendsto f l (𝓝 x)) (hq : Tendsto q l atTop) (c : ℝ) :
    Tendsto (fun i => ‖left c (fourier (run (q i) (f i)))‖ ^ 2) l (𝓝 0) := by
  have hp := moving_input (q := q) c hf ((pull_top c x).comp hq)
  simpa only [pull_norm,mass,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using hp.norm.pow 2

theorem retreat_along (hf : Tendsto f l (𝓝 x)) (hq : Tendsto q l atBot) (c : ℝ) :
    Tendsto (fun i => ‖left c (fourier (run (q i) (f i)))‖ ^ 2) l (𝓝 (‖x‖^2)) := by
  have hp := moving_input (q := q) c hf ((pull_bot c x).comp hq)
  simpa only [pull_norm,mass] using hp.norm.pow 2

theorem escape (f : Kin E) (c : ℝ) :
    Tendsto (fun q : ℝ => ‖left c (fourier (run q f))‖ ^ 2) atTop (𝓝 0) :=
  escape_along (tendsto_const_nhds (x := f)) tendsto_id c

theorem retreat (f : Kin E) (c : ℝ) :
    Tendsto (fun q : ℝ => ‖left c (fourier (run q f))‖ ^ 2) atBot (𝓝 (‖f‖^2)) :=
  retreat_along (tendsto_const_nhds (x := f)) tendsto_id c

theorem escape_scalar (f : Weyl.H) (c : ℝ) :
    Tendsto (fun q : ℝ => ‖left c (Weyl.fourier (run q f))‖ ^ 2) atTop (𝓝 0) := by
  simpa only [ArealFourier.fourier_scalar] using escape (E := ℂ) f c

theorem retreat_scalar (f : Weyl.H) (c : ℝ) :
    Tendsto (fun q : ℝ => ‖left c (Weyl.fourier (run q f))‖ ^ 2) atBot (𝓝 (‖f‖^2)) := by
  simpa only [ArealFourier.fourier_scalar] using retreat (E := ℂ) f c

#print axioms pull_bound
#print axioms escape_along
#print axioms retreat_along
#print axioms escape
#print axioms retreat
#print axioms escape_scalar
#print axioms retreat_scalar
end ADM.Gowdy.VolumeUVRun
