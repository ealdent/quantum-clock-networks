import SplitTransverseWaveBase

/-! The continuum coefficient of the transverse test by periodic integration by parts. -/
noncomputable section
namespace ADM.Split.TransverseWave
open SplitLimit TorusSpace Finset SplitADM Repeat Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

private def envelope : R := (1 + cs 0)^2 * (sn 0)^2

private theorem envelope_avg : avg envelope = 5/8 := by
  let F := (6:ℕ) • (sn 0 ^ 3 * cs 0) + (16:ℕ) • (sn 0 ^ 3) - (15:ℕ) • (sn 0 * cs 0)
  have hd : chart.d 0 F = (24:ℕ) • envelope - (15:ℕ) • (1 : R) := by
    rw [map_sub, map_add, map_nsmul, map_nsmul, map_nsmul]
    simp only [envelope, Derivation.leibniz, Derivation.leibniz_pow, d_sn, d_cs,
      if_true, smul_eq_mul, nsmul_eq_mul]
    apply eval_ext
    intro x
    norm_num [map_ofNat]
    linear_combination -(15 + 6 * Real.sin (x 0) ^ 2) * Real.sin_sq_add_cos_sq (x 0)
  have he := stokes 0 F
  rw [hd, map_sub, map_nsmul, map_nsmul, avg_one, nsmul_eq_mul, nsmul_eq_mul] at he
  norm_num at he
  linarith

private theorem cos_factor (f : R) (hf : chart.d 1 f = 0) :
    avg (f * (cs 1 ^ 2)) = avg f / 2 := by
  have hd : chart.d 1 (sn 1 * cs 1) = cs 1 ^ 2 + cs 1 ^ 2 - 1 := by
    rw [Derivation.leibniz, d_sn, d_cs, if_pos rfl, if_pos rfl, smul_eq_mul, smul_eq_mul]
    apply eval_ext
    intro x
    simp
    linear_combination -(Real.sin_sq_add_cos_sq (x 1))
  have he := stokes 1 (f * (sn 1 * cs 1))
  rw [Derivation.leibniz, hf, hd, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    mul_sub, mul_add, mul_one, map_sub, map_add] at he
  linarith

theorem continuum : avg ((chart.d 0 c)^2 * (chart.d 1 w)^2) = 5/4 := by
  have h : chart.d 1 envelope = 0 := by
    simp +decide [envelope, sq, Derivation.leibniz, d_sn, d_cs]
  have he : (chart.d 0 c)^2 * (chart.d 1 w)^2 = (4:ℕ) • (envelope * cs 1 ^ 2) := by
    rw [c_eq, sq (1 + cs 0), Derivation.leibniz, map_add, Derivation.map_one_eq_zero, d_cs,
      w, d_sn, if_pos rfl, if_pos rfl, smul_eq_mul, nsmul_eq_mul, envelope]
    apply eval_ext
    intro x
    norm_num [map_ofNat]
    ring
  rw [he, map_nsmul, nsmul_eq_mul, cos_factor _ h, envelope_avg]
  norm_num

#print axioms continuum
end ADM.Split.TransverseWave
