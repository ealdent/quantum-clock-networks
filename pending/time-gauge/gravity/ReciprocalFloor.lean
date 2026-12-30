import ReciprocalBound

/-! # A finite quantitative obstruction to spatial symmetry and metric order -/
noncomputable section
namespace ADM.Quantum.Reciprocal
open TorusSpace Wheeler HJ Half Weight
open Positivity (axisShift axis_dir)
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1100000

variable {A B : L} {r : ℝ}

variable (ℓ : Wave →ₗ[ℂ] ℂ)

theorem response (hA : DensityFactor A r) (hB : DensityFactor B (-r)) :
    ‖ℓ (difference A B)‖ = |r| * ‖ℓ (atom A + atom B)‖ := by
  rw [paired_shift hA hB,map_smul,smul_eq_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Only the single order inequality on the reciprocal gap is needed. -/
theorem floor (hA : DensityFactor A r) (hB : DensityFactor B (-r))
    (h : 0 ≤ (ℓ (gap A B)).re) :
    2 * |r| * (ℓ seed).re ≤ ‖ℓ (difference A B)‖ := by
  rw [response ℓ hA hB]
  rw [gap,map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re] at h
  norm_num at h
  rw [show 2 * |r| * (ℓ seed).re = |r| * (2 * (ℓ seed).re) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [map_add,Complex.add_re]
  exact h

theorem either_probe (hA : DensityFactor A r) (hB : DensityFactor B (-r))
    (h : 0 ≤ (ℓ (gap A B)).re) (hn : ℓ seed = 1) :
    |r| ≤ ‖ℓ (D (axisShift 0 (cs 0)) (probe A B (sn 0)))‖ ∨
    |r| ≤ ‖ℓ (D (axisShift 0 (sn 0)) (probe A B (cs 0)))‖ := by
  have e := floor ℓ hA hB h
  rw [hn,Complex.one_re,mul_one,difference,map_sub] at e
  have j := e.trans (norm_sub_le _ _)
  by_contra! hn'
  linarith

theorem no_order (hA : DensityFactor A r) (hB : DensityFactor B (-r)) (hr : r ≠ 0)
    (h : 0 ≤ (ℓ (gap A B)).re) (hs : ℓ (difference A B) = 0) :
    (ℓ seed).re ≤ 0 := by
  have e := floor ℓ hA hB h
  rw [hs,norm_zero] at e
  exact nonpos_of_mul_nonpos_right e (mul_pos zero_lt_two (abs_pos.mpr hr))

#print axioms response
#print axioms floor
#print axioms either_probe
#print axioms no_order
end ADM.Quantum.Reciprocal
