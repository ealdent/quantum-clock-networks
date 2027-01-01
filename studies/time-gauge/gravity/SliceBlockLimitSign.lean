import TorusSharpClip
import TorusSharpDiagonal

/-! # Exact sign and injectivity for the overshooting clip -/
noncomputable section
namespace ADM.Slice.Block.Limit
open Quantum hiding kernel
open Quantum.Sharp MeasureTheory Filter
open scoped InnerProduct InnerProductSpace Real Topology
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
open TorusAtlas.Clip (factor_pos)
variable {a k t : ℝ}

private theorem reflection (a k t : ℝ) :
    smear (clipped a k) (-t) = -smear (clipped a k) t := by
  rw [smear,← integral_neg_eq_self _ volume,smear,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have h : kernel (-x) (-t) = kernel x t := by
    unfold kernel
    rw [show -x - -t / 2 = -(x-t/2) by ring, neg_sq]
  rw [h,clipped_odd,mul_neg]

private theorem signed_diff (a : ℝ) (hk : 0 < k) (ht : 0 < t) (x : ℝ) (hx : x ≠ 0) :
    0 < kernel x t * clipped a k x - kernel x (-t) * clipped a k x := by
  rw [← sub_mul]
  have hπ : 0 < Real.sqrt (2/π) := by positivity
  rcases lt_or_gt_of_ne hx with hn|hp
  · apply mul_pos_of_neg_of_neg
    · apply sub_neg.mpr
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (by nlinarith only [mul_neg_of_neg_of_pos hn ht])) hπ
    · exact mul_neg_of_pos_of_neg (factor_pos _) (mul_neg_of_pos_of_neg hk hn)
  · apply mul_pos
    · apply sub_pos.mpr
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (by nlinarith only [mul_pos hp ht])) hπ
    · exact mul_pos (factor_pos _) (mul_pos hk hp)

theorem smear_positive (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) :
    0 < smear (clipped a k) t := by
  let f (r x : ℝ) := kernel x r * clipped a k x
  have hc (r : ℝ) : Continuous (f r) :=
    (show Continuous (fun x => kernel x r) by unfold kernel; fun_prop).mul
      (clipped_continuous a k)
  have hi (r : ℝ) : Integrable (f r) := Peak.weighted (clipped_continuous a k) (clipped_le ha k) r
  have hn : 0 ≤ f t - f (-t) := by
    intro x
    by_cases hx : x = 0
    · simp [hx,f,clipped,TorusAtlas.Clip.single,TorusAtlas.Clip.radial]
    · exact (signed_diff a hk ht x hx).le
  have he : smear (clipped a k) (-t) < smear (clipped a k) t := by
    change (∫ x, f (-t) x) < ∫ x, f t x
    rw [← sub_pos,← integral_sub (hi t) (hi (-t))]
    exact integral_pos_of_integrable_nonneg_nonzero ((hc t).sub (hc (-t)))
      ((hi t).sub (hi (-t))) hn (signed_diff a hk ht 1 one_ne_zero).ne'
  rw [reflection] at he
  linarith

theorem smear_ne (ha : 0 < a) (hk : 0 < k) (ht : t ≠ 0) :
    smear (clipped a k) t ≠ 0 := by
  rcases lt_or_gt_of_ne ht with hn|hp
  · have h := smear_positive ha hk (neg_pos.mpr hn)
    rw [reflection] at h
    exact (neg_pos.mp h).ne
  · exact (smear_positive ha hk hp).ne'

theorem quant_injective (ha : 0 < a) (hk : 0 < k) :
    Function.Injective (quant (clipped_continuous a k) (clipped_le ha k)) := by
  intro v w he
  apply transform.injective
  apply Lp.ext
  have hz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hv := transform_quant_ae (clipped_continuous a k) (clipped_le ha k) v
  rw [he] at hv
  filter_upwards [hz,hv,transform_quant_ae (clipped_continuous a k) (clipped_le ha k) w]
    with t ht h₁ h₂
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (smear_ne ha hk ht)) (h₁.symm.trans h₂)

#print axioms smear_positive
#print axioms quant_injective
end ADM.Slice.Block.Limit
