import GowdyChargeBase

/-! # Charged oscillator columns

The binomial series gives square summability for every finite charge.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

theorem ratio_lt (z : Labels) : ‖z.val.2 / z.val.1‖ < 1 := by
  have hp : 0 < ‖z.val.1‖ := by
    nlinarith only [z.property, norm_nonneg z.val.1, sq_nonneg ‖z.val.2‖]
  rw [norm_div, div_lt_one hp]
  nlinarith only [z.property, hp, norm_nonneg z.val.2]

theorem coeff_norm_sq (d j : ℕ) : ‖coeff d j‖ ^ 2 = ((j + d).choose d : ℝ) := by
  rw [coeff, Mode.root, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
  positivity

theorem amp_mem (d : ℕ) (z : Labels) : Memℓp (amp d z) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hr : ‖‖z.val.2 / z.val.1‖ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (norm_nonneg _) (ratio_lt z) (by decide)
  refine ((hasSum_choose_mul_geometric_of_norm_lt_one d hr).summable.mul_left
    (‖z.val.1⁻¹ ^ (d+1)‖ ^ 2)).congr ?_
  intro j
  rw [amp, norm_mul, norm_mul, mul_pow, mul_pow, coeff_norm_sq, norm_pow _ j,
    pow_right_comm _ j 2]
  ring

def state (d : ℕ) (z : Labels) : Oscillator := ⟨amp d z, amp_mem d z⟩

theorem state_apply (d : ℕ) (z : Labels) (j : ℕ) : state d z j = amp d z j := rfl

theorem state_zero (z : Labels) : state 0 z = VolumeUV.ray z := by
  ext j
  exact amp_zero z j

#print axioms ratio_lt
#print axioms coeff_norm_sq
#print axioms amp_mem
#print axioms state
#print axioms state_apply
#print axioms state_zero

end ADM.Gowdy.VolumeUV.Charged
