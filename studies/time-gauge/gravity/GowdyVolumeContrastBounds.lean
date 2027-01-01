import GowdyVolumeContrastBase

/-! # Bounds independent of the number of spatial sites -/
noncomputable section
namespace ADM.Gowdy.VolumeContrast
open Filter Set VolumeGraph VolumeRotor VolumeTrial VolumeAccel
open VolumePhase (μ action)
open VolumeProp (Model U)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 3400
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 3600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N]

private theorem bounded_action {A : Model E} {B D P d : ℝ}
    (hb : VolumeKickLimit.Bounds A N B P d) (hD : 0 < D) (hB : B ≤ D)
    (x : E) (hx : ‖x‖ = 1) {t : ℝ} (ht : |t| ≤ 1) :
    |action A x N t| ≤ D := by
  refine (VolumePhase.action_bound A x (s := N) (H := D) ?_).trans
    ((mul_le_mul_of_nonneg_left ht hD.le).trans_eq (mul_one _))
  intro r hr
  have hc := (hb 0 zero_le_one r
    (hr.2.trans (max_le zero_le_one ((le_abs_self t).trans ht)))).1.norm
  have he := mean_bound _ (U A N 0 r x) hc
  rw [LinearIsometryEquiv.norm_map, hx, one_pow, mul_one, Real.norm_eq_abs] at he
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  change mean (A.C r) (U A N 0 r x) / (N:ℝ)^2 ≤ D
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [mul_comm D]
  exact ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))

private theorem original_action (D : VolumeGraph.Lattice N E) (x : fixed D) (t : ℝ) :
    action (physical D) x N t = action (model D) x.val N t := by
  apply intervalIntegral.integral_congr
  intro r _
  let y := U (physical D) N 0 r x
  change (⟪(y : E),((physical D).C r y : E)⟫_ℂ).re / (N:ℝ)^2 = _
  rw [physical_C]
  unfold y
  rw [physical_U]
  rfl

private theorem moving_action (D : VolumeGraph.Lattice N E) (x : fixed D) (t : ℝ) :
    action (VolumeMoving.physical D) x N t = action (VolumeMoving.model D) x.val N t := by
  apply intervalIntegral.integral_congr
  intro r _
  let y := U (VolumeMoving.physical D) N 0 r x
  change (⟪(y : E),((VolumeMoving.physical D).C r y : E)⟫_ℂ).re / (N:ℝ)^2 = _
  rw [VolumeMoving.physical_C]
  unfold y
  rw [VolumeMoving.physical_U]
  rfl

/-- A single bound works for both regulators and every normalized physical input. -/
theorem action_bounds (m : ℕ) [NeZero m] (δ η hbar : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (x : fixed (lattice N m δ η hbar)) (t : ℝ),
      ‖x‖ = 1 → |t| ≤ 1 →
      |action (regulator N m δ η hbar) x N t| ≤ D ∧
      |action (VolumeMoving.physical (lattice N m δ η hbar)) x N t| ≤ D := by
  let K := VolumeSites.size m δ η hbar
  let X := VolumeSites.cellBound K 1
  let Y := VolumeMoving.cellBound K 1
  let D := |X| + |Y| + 1
  have hD : 0 < D := by unfold D; positivity
  have hX : X ≤ D := (le_abs_self X).trans ((le_add_of_nonneg_right
    (abs_nonneg Y)).trans (le_add_of_nonneg_right zero_le_one))
  have hY : Y ≤ D := (le_abs_self Y).trans ((le_add_of_nonneg_left
    (abs_nonneg X)).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨D, hD, ?_⟩
  intro N _ x t hx ht
  rw [regulator, original_action, moving_action]
  exact ⟨bounded_action (VolumeKickLimit.original_bounds δ η hbar) hD hX x.val hx ht,
    bounded_action (VolumeKickLimit.moving_bounds δ η hbar) hD hY x.val hx ht⟩

#print axioms action_bounds

end ADM.Gowdy.VolumeContrast
