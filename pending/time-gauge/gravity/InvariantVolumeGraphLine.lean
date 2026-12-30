import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! # Removing the sine weight by differentiation

For E(t)=cos(t)f(t)−sin(t)f'(t), its derivative only contains the
weighted values of f and f''. We first bound E at a nonzero anchor.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open Set
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

namespace Thin

theorem sine_removal {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hs : r < Real.pi)
    (h₀ : ∀ u : ℝ, |u| ≤ r → |Real.sin u * f u| ≤ 1)
    (h₁ : ∀ u : ℝ, |u| ≤ r → |Real.sin u * g u| ≤ 1)
    (h₂ : ∀ u : ℝ, |u| ≤ r → |Real.sin u * h u| ≤ 1)
    (t : ℝ) (ht : |t| ≤ r) : |f t| ≤ 2*(4*r + (Real.sin r)⁻¹ + 2) := by
  let E := fun v => Real.cos v * f v - Real.sin v * g v
  let d := fun v => -(Real.sin v * f v) - Real.sin v * h v
  have hd (v : ℝ) : HasDerivAt E (d v) v := by
    convert (((Real.hasDerivAt_cos v).mul (hf v)).sub
      ((Real.hasDerivAt_sin v).mul (hg v))) using 1
    unfold d
    ring
  have hb (v : ℝ) (hv : v ∈ Icc (-r) r) : ‖d v‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [h₀ v (abs_le.mpr hv),h₂ v (abs_le.mpr hv)]
  have ha := abs_of_pos hr
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hd v).hasDerivWithinAt) hb (convex_Icc _ _)
    (abs_le.mp ha.le) (abs_le.mp ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
  have ht' : |t-r| ≤ 2*r := by linarith only [abs_sub t r,ht,ha]
  have hs' := Real.sin_pos_of_pos_of_lt_pi hr hs
  have hf' : |f r| ≤ (Real.sin r)⁻¹ := by
    have hq := h₀ r ha.le
    rw [abs_mul,abs_of_pos hs'] at hq
    rw [← one_div,le_div_iff₀ hs',mul_comm]
    exact hq
  have he : |E r| ≤ (Real.sin r)⁻¹ + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ (h₁ r ha.le))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one r)).trans hf'
  have hcos : 1/2 ≤ Real.cos t := by
    have hsq := (sq_le_one_iff_abs_le_one t).mpr (ht.trans hu)
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have ht₀ : 1/2 * |f t| ≤ |E t - E r| + |E r| + 1 := by
    calc
      _ ≤ |Real.cos t * f t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcos.trans (le_abs_self _)) (abs_nonneg _)
      _ = |E t - E r + E r + Real.sin t * g t| := by unfold E; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (h₁ t ht))
  linarith

#print axioms sine_removal
end Thin
end ADM.Quantum.HJ.Oscillation.Sampling
