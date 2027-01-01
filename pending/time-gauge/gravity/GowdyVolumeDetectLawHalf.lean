import GowdyVolumeDetect

/-! # Exact half-line commutation defect

For either sign of the integrated relative action, the two half-line
events are nested. The absolute change of their probabilities is
exactly the squared norm of the commutation defect on that vector. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetectLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run mass mass_antitone run_zero run_cancel)
open ArealFourier (fourier)
open ArealWindow (event_ae event_inner event_le event_idem)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x : Kin E} {a b t p R M d : ℝ}

/-- Position half-line projection written in the momentum representation. -/
def half (c : ℝ) (x : Kin E) : Kin E := fourier.symm (left c (fourier x))

theorem half_fourier (c : ℝ) (x : Kin E) : fourier (half c x) = left c (fourier x) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem half_sq (c : ℝ) (x : Kin E) : ‖half c x‖^2 = mass c x := by
  rw [half,LinearIsometryEquiv.norm_map,mass]

theorem half_inner (c : ℝ) (x y : Kin E) : ⟪half c x,y⟫_ℂ = ⟪x,half c y⟫_ℂ := by
  rw [← fourier.inner_map_map (half c x) y,← fourier.inner_map_map x (half c y),
    half_fourier,half_fourier]
  exact event_inner _ _ _

theorem half_idem (c : ℝ) (x : Kin E) : half c (half c x) = half c x := by
  apply fourier.injective
  rw [half_fourier,half_fourier]
  exact event_idem _ _

theorem half_sub (c : ℝ) (x y : Kin E) : half c (x-y) = half c x - half c y := by
  unfold half
  rw [map_sub,map_sub,map_sub]

theorem nested (ht : 0 ≤ t) (c : ℝ) (x : Kin E) :
    half c (run t (half c x)) = half c (run t x) := by
  have he := VolumeSubtract.mass_le ht c (x - half c x)
  rw [← half_sq,← half_sq,map_sub,half_sub,half_sub,half_idem,sub_self,norm_zero,
    zero_pow (by decide : 2 ≠ 0)] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))).symm

private theorem positive_gap (ht : 0 ≤ t) (c : ℝ) (x : Kin E) :
    ‖half c (run t x) - run t (half c x)‖^2 = mass c x - mass c (run t x) := by
  have he : ⟪half c (run t x),run t (half c x)⟫_ℂ =
      ⟪half c (run t x),half c (run t x)⟫_ℂ := by
    rw [half_inner,nested ht,half_inner,half_idem]
  rw [norm_sub_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,
    half_sq,half_sq]
  ring

theorem half_gap (c t : ℝ) (x : Kin E) :
    ‖half c (run t x) - run t (half c x)‖^2 = |mass c (run t x) - mass c x| := by
  rcases le_total 0 t with ht | ht
  · rw [positive_gap ht,abs_sub_comm,abs_of_nonneg
      (sub_nonneg.mpr (VolumeSubtract.mass_le ht c x))]
  have he := positive_gap (neg_nonneg.mpr ht) c (run t x)
  rw [run_cancel,← (run t).norm_map (half c x - run (-t) (half c (run t x))),
    map_sub,← VolumeSubtract.run_add,add_neg_cancel,run_zero,norm_sub_rev] at he
  rw [he,abs_of_nonneg]
  exact (sq_nonneg _).trans_eq he

theorem mass_control {y : Kin E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (c : ℝ) :
    |mass c x - mass c y| ≤ 2 * ‖x-y‖ := by
  simpa only [below,slice_zero,mass] using
    below_difference (VolumeSubtract.scalar E) hx hy 0 c

#print axioms half
#print axioms half_fourier
#print axioms half_sq
#print axioms half_inner
#print axioms half_idem
#print axioms half_sub
#print axioms nested
#print axioms half_gap
#print axioms mass_control

end ADM.Gowdy.VolumeDetectLaw
