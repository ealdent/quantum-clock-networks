import GowdyVolumeUVPhaseCalc

/-! # Frequency-independent quadratic vacuum bound over a short time

An exact rotating factor eliminates the frequency from the second
equation. Two applications of the mean-value bound give the result
without differentiating twice.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Pair
variable {w a b : ℝ} (p : Pair w a)

theorem short_v (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖p.v b‖ ≤ Real.exp 2 * |b-a| := by
  let f (t : ℝ) := Complex.exp (Phase.d w t) * p.v t
  let g (t : ℝ) := Complex.exp (Phase.d w t) * (p.u t/2)
  have hd (t) : HasDerivAt f (g t) t := by
    have hdv : HasDerivAt p.v (p.u t / 2 - Phase.d w t * p.v t) t := p.dv t
    refine ((Phase.d_derivative w t).cexp.mul hdv).congr_deriv ?_
    unfold g
    ring
  have hi : uIcc a b ⊆ Icc (-1) 1 := uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb)
  have hg (t) (ht : t ∈ uIcc a b) : ‖g t‖ ≤ Real.exp 2 := by
    have hu := p.u_growth ha (abs_le.mpr (hi ht))
    rw [abs_one,mul_one] at hu
    unfold g
    rw [norm_mul, Phase.exp_d_norm, one_mul, norm_div, norm_two_c]
    exact (half_le_self (norm_nonneg _)).trans hu
  have he := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun t _ => (hd t).hasDerivWithinAt) hg left_mem_uIcc right_mem_uIcc
  unfold f at he
  rw [p.v_init, mul_zero, sub_zero, norm_mul, Phase.exp_d_norm, one_mul, Real.norm_eq_abs] at he
  exact he

theorem short_vac (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖p.vac b - 1‖ ≤ Real.exp 2 * |b-a|^2 := by
  have hi : uIcc a b ⊆ Icc (-1) 1 := uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb)
  have hg (t) (ht : t ∈ uIcc a b) : ‖p.v t / 2‖ ≤ Real.exp 2 * |b-a| := by
    have hu : |t-a| ≤ |b-a| := abs_sub_left_of_mem_uIcc ht
    rw [norm_div, norm_two_c]
    exact (half_le_self (norm_nonneg _)).trans
      ((p.short_v ha (abs_le.mpr (hi ht))).trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le))
  have he := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := p.u) (f' := fun t => p.v t/2) (fun t _ => (p.du t).hasDerivWithinAt)
    hg left_mem_uIcc right_mem_uIcc
  rw [p.u_init, Real.norm_eq_abs, mul_assoc, ← sq] at he
  have hmul : p.vac b - 1 = p.vac b * (1 - p.u b) := by
    rw [vac, mul_sub, mul_one, inv_mul_cancel₀ (p.un b)]
  rw [hmul, norm_mul, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.vac_le b)).trans he

#print axioms short_v
#print axioms short_vac

end Pair
end ADM.Gowdy.VolumeUV
