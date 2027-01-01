import GowdyVolumeUVGumbel
import GowdyVolumeUVGammaProd

/-! # Strict separation of noise scales

The first oscillator gives a fixed gap in squared modulus. Removing its
factor leaves a product ordered term by term, so the gap persists in the
limit as long as the characteristic function is nonzero.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 650000

theorem noise_char_ne (α t : ℝ) : charFun (noise α) t ≠ 0 := by
  rw [noise_char]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (by simp))

private def factor (x : ℝ) (n : ℕ) : ℝ := (1 + (x / ((n:ℝ)+1))^2)⁻¹

private theorem factor_eq (x : ℝ) (n : ℕ) :
    ‖Weyl.phase (-(x/((n:ℝ)+1))) *
      (1 - Complex.I * ((x/((n:ℝ)+1):ℝ):ℂ))⁻¹‖^2 = factor x n := by
  rw [norm_mul,Weyl.phase_norm,one_mul,norm_inv,inv_pow,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [factor,pow_two,-Complex.ofReal_div]

private theorem tail_product (α t : ℝ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, factor (-α*t) (n+1)) atTop
      (𝓝 (‖charFun (noise α) t‖^2 * (1 + (-α*t)^2))) := by
  rw [noise_char]
  have he := (tendsto_add_atTop_iff_nat 1).mpr ((centered_product (-α*t)).norm.pow 2)
  refine (he.mul_const (1 + (-α*t)^2)).congr fun N => ?_
  rw [norm_prod,← Finset.prod_pow]
  simp_rw [factor_eq]
  have h0 : factor (-α*t) 0 = (1 + (-α*t)^2)⁻¹ := by simp [factor]
  rw [Finset.prod_range_succ',h0,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

/-- A quantitative comparison retaining the contribution of the first mode. -/
theorem noise_char_bound {α β t : ℝ} (h : α^2 ≤ β^2) :
    ‖charFun (noise β) t‖^2 * (1 + (-β*t)^2) ≤
      ‖charFun (noise α) t‖^2 * (1 + (-α*t)^2) := by
  apply le_of_tendsto_of_tendsto' (tail_product β t) (tail_product α t)
  intro N
  refine Finset.prod_le_prod (fun _ _ => by unfold factor; positivity) ?_
  intro n _
  unfold factor
  refine inv_anti₀ (by positivity) (add_le_add le_rfl ?_)
  rw [div_pow,div_pow,mul_pow,mul_pow,neg_sq,neg_sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg t)) (sq_nonneg _)

theorem noise_char_lt {α β t : ℝ} (ha : 0 < α) (hb : α < β) (ht : t ≠ 0) :
    ‖charFun (noise β) t‖ < ‖charFun (noise α) t‖ := by
  have hs := (sq_lt_sq₀ ha.le (ha.trans hb).le).mpr hb
  have hz : 1 + (-α*t)^2 < 1 + (-β*t)^2 := by
    rw [mul_pow,mul_pow,neg_sq,neg_sq]
    exact add_lt_add_left (mul_lt_mul_of_pos_right hs (sq_pos_of_ne_zero ht)) _
  have hp := norm_pos_iff.mpr (noise_char_ne β t)
  apply (sq_lt_sq₀ hp.le (norm_nonneg _)).mp
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < 1 + (-α*t)^2)).mp
  exact (mul_lt_mul_of_pos_left hz (pow_pos hp 2)).trans_le (noise_char_bound hs.le)

#print axioms noise_char_ne
#print axioms noise_char_bound
#print axioms noise_char_lt

end ADM.Gowdy.VolumeUVGamma
