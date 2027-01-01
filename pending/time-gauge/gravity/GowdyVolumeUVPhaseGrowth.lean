import GowdyVolumeUVBase

/-! # Uniform bound on the first column of a polarized oscillator

The determinant bounds the logarithmic derivative of the squared norm.
The estimate is uniform in both the magnitude and sign of the frequency.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set Complex
open scoped Topology InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

variable {w a b T : ℝ}

theorem norm_two_c : ‖(2 : ℂ)‖ = 2 := by
  simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)

theorem strip_distance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {D : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hd : ∀ t, |t| ≤ T → ‖f' t‖ ≤ D) (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖f b - f a‖ ≤ D * (2*|T|) := by
  have hi : uIcc a b ⊆ Icc (-T) T := uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb)
  have hs := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := D) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => hd t (abs_le.mpr (hi ht))) left_mem_uIcc right_mem_uIcc
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hd a ha)))
  rw [Real.norm_eq_abs, two_mul]
  exact (abs_sub b a).trans (add_le_add (hb.trans (le_abs_self _)) (ha.trans (le_abs_self _)))

namespace Pair

variable (p : Pair w a)

theorem v_le_u (t : ℝ) : ‖p.v t‖ ≤ ‖p.u t‖ := by
  nlinarith only [p.det t, norm_nonneg (p.u t), norm_nonneg (p.v t)]

theorem u_growth (ha : |a| ≤ T) (hb : |b| ≤ T) : ‖p.u b‖ ≤ Real.exp (2*|T|) := by
  let g (t : ℝ) := Real.log (‖p.u t‖^2)
  let g' (t : ℝ) := 2 * ⟪p.u t, p.v t / 2⟫_ℝ / ‖p.u t‖^2
  have hh (t) : 0 < ‖p.u t‖ := norm_pos_iff.mpr (p.un t)
  have hg (t) : HasDerivAt g (g' t) t :=
    (p.du t).norm_sq.log (pow_ne_zero _ (hh t).ne')
  have hd (t : ℝ) (_ : |t| ≤ T) : ‖g' t‖ ≤ 1 := by
    unfold g'
    rw [norm_div, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_of_nonneg (sq_nonneg _), div_le_one (sq_pos_of_pos (hh t))]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) (by norm_num)).trans ?_
    rw [norm_div, norm_two_c, show 2 * (‖p.u t‖ * (‖p.v t‖ / 2)) =
      ‖p.u t‖ * ‖p.v t‖ by ring, sq]
    exact mul_le_mul_of_nonneg_left (p.v_le_u t) (norm_nonneg _)
  have h := strip_distance hg hd ha hb
  have h₀ : g a = 0 := by simp only [g, p.u_init, norm_one, one_pow, Real.log_one]
  rw [h₀, sub_zero, Real.norm_eq_abs, one_mul] at h
  have he := Real.exp_le_exp.mpr ((le_abs_self _).trans h)
  unfold g at he
  rw [Real.exp_log (sq_pos_of_pos (hh b))] at he
  exact (le_self_pow₀ (p.one_le b) (by decide : (2 : ℕ) ≠ 0)).trans he

end Pair

#print axioms norm_two_c
#print axioms strip_distance
#print axioms Pair.v_le_u
#print axioms Pair.u_growth

end ADM.Gowdy.VolumeUV
