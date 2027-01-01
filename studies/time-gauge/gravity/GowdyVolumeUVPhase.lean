import GowdyVolumeUVPhaseBound

/-! # Polarized vacuum phase at high signed frequency

The bounds hold for all nonzero frequencies, forward or backward in
log area. Inverting the rotated first column costs no norm factor by
the determinant identity.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set Complex
open scoped Topology InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

open Phase

theorem vacuum_estimate {w a b T : ℝ} (p : Pair w a)
    (hw : w ≠ 0) (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖Complex.exp (-I * (theta w a b:ℂ)) * p.vac b - 1‖ ≤ secondBound T / w^2 := by
  let x := (turn w a b)⁻¹ * p.vac b
  have hprod : turn w a b * p.u b * x = 1 := by
    have ht : turn w a b ≠ 0 := Complex.exp_ne_zero _
    unfold x
    rw [Pair.vac, mul_mul_mul_comm, mul_inv_cancel₀ ht, mul_inv_cancel₀ (p.un b), one_mul]
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [norm_mul, norm_inv, turn_norm, inv_one, one_mul]
    exact p.vac_le b
  have he : x - 1 = (1 - turn w a b * p.u b) * x := by rw [sub_mul, one_mul, hprod]
  rw [neg_mul, Complex.exp_neg]
  change ‖x - 1‖ ≤ _
  rw [he, norm_mul, norm_sub_rev]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans (slow_estimate p hw ha hb)

/-- A single constant on the log-area strip, for either sign of frequency. -/
theorem phase_bound_ne (T : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {w a : ℝ} (p : Pair w a) (b : ℝ), w ≠ 0 → |a| ≤ T → |b| ≤ T →
    ‖p.v b‖ ≤ C / |w| ∧
      ‖Complex.exp (-I * (theta w a b:ℂ)) * p.vac b - 1‖ ≤ C / w^2 := by
  refine ⟨max (firstBound T) (secondBound T), (firstBound_pos T).trans_le (le_max_left _ _), ?_⟩
  intro w a p b hw ha hb
  exact ⟨(fast_estimate p hw ha hb).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    (vacuum_estimate p hw ha hb).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem phase_bound (T : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {w a : ℝ} (p : Pair w a) (b : ℝ), 1 ≤ |w| → |a| ≤ T → |b| ≤ T →
    ‖p.v b‖ ≤ C / |w| ∧
      ‖Complex.exp (-I * (theta w a b:ℂ)) * p.vac b - 1‖ ≤ C / w^2 := by
  obtain ⟨C, hC, h⟩ := phase_bound_ne T
  refine ⟨C, hC, ?_⟩
  intro w a p b hw
  exact h p b (abs_pos.mp (zero_lt_one.trans_le hw))

#print axioms vacuum_estimate
#print axioms phase_bound_ne
#print axioms phase_bound

end ADM.Gowdy.VolumeUV
