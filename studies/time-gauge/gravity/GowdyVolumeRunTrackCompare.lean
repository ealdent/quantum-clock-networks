import GowdyVolumeRunTrackBase

/-! # Comparing a corrected packet to its translated target

The phase error of an already tracked packet is exactly the error of a
scalar model at the same carrier. This equality works on all L² packets.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem phase_factor (a b y p d r : ℝ) (z : ℂ) (x : E) :
    ‖phase a • phase y • z • phase (p*d) • x -
      phase b • phase y • z • phase (p*(d-r)) • x‖ =
      ‖z‖ * ‖phase a • x - phase (p*(-r)) • phase b • x‖ := by
  have hc : phase a • phase y • z • phase (p*d) • x -
      phase b • phase y • z • phase (p*(d-r)) • x =
      z • phase y • phase (p*d) • (phase a • x - phase (p*(-r)) • phase b • x) := by
    rw [show p*(d-r) = p*d+p*(-r) by ring,Weyl.phase_add]
    simp only [smul_sub,smul_smul]
    congr 2 <;> ring
  rw [hc,norm_smul,norm_smul,norm_smul,Weyl.phase_norm,Weyl.phase_norm,one_mul,one_mul]

private theorem shift_run (q s : ℝ) (x : Kin E) :
    ⇑(shift (-s) (run (-q) (shift s x))) =ᵐ[volume]
      fun p => phase (q / (s+p)) • x p := by
  filter_upwards [shift_ae (-s) (run (-q) (shift s x)),
    Weyl.shift_ae (-s) (VolumeSubtract.run_ae (-q) (shift s x)),
    Weyl.shift_ae (-s) (shift_ae s x)] with p hp ha hb
  rw [hp,ha,hb,sub_neg_eq_add,add_sub_cancel_right,neg_neg,add_comm p s]

variable (A : Model E) (v : E) (s t d q r : ℝ) (f : Weyl.H)

def corrected : Kin E := phase (q/s) • shift s (target A v s t (d-r) f)

theorem exact_error :
    ‖run (-q) (shift s (target A v s t d f)) - corrected A v s t d q r f‖ =
      ‖output (scalar E) (U A s 0 t v) s (-q) f -
        target (scalar E) (U A s 0 t v) s (-q) (-r) f‖ := by
  let x := target A v s t d f
  let y := target A v s t (d-r) f
  let h := shift (-s) (run (-q) (shift s x))
  let z := output (scalar E) (U A s 0 t v) s (-q) f -
    target (scalar E) (U A s 0 t v) s (-q) (-r) f
  have he : ∀ᵐ p : ℝ, ‖(h - phase (q/s) • y) p‖ = ‖z p‖ := by
    filter_upwards [Lp.coeFn_sub h (phase (q/s) • y),Lp.coeFn_smul (phase (q/s)) y,
      shift_run q s x,target_ae A v s t d f,target_ae A v s t (d-r) f,
      distance_ae (scalar E) (U A s 0 t v) s (-q) (-r) f] with p hp he hh hx hy hz
    rw [hp,Pi.sub_apply,he,Pi.smul_apply]
    unfold h z
    rw [hh,hz,VolumeSubtract.scalar_fibre,VolumeSubtract.scalar_fibre,neg_neg]
    unfold x y
    rw [hx,hy]
    exact phase_factor _ _ _ _ _ _ _ _
  rw [← (shift (-s)).norm_map (run (-q) _ - _),map_sub,corrected,
    map_smul,← shift_add,neg_add_cancel,shift_zero]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ hi => hi.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ hi => hi.ge))

theorem error_bound :
    ‖run (-q) (evolved A v s t f) - corrected A v s t d q r f‖ ≤
      ‖evolved A v s t f - shift s (target A v s t d f)‖ +
      ‖output (scalar E) (U A s 0 t v) s (-q) f -
        target (scalar E) (U A s 0 t v) s (-q) (-r) f‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run (-q) (shift s (target A v s t d f))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,exact_error]

#print axioms corrected
#print axioms exact_error
#print axioms error_bound
end ADM.Gowdy.VolumeRunTrack
