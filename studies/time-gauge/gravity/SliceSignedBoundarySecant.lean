import SliceSignedBoundaryRadial

/-! # Pointwise secant estimate at the characteristic boundary -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

namespace Boundary
variable {a b t : ℝ}

private theorem sqrt_secant {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ (x-y)^2/x := by
  have he : x-y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    rw [mul_comm (Real.sqrt x - Real.sqrt y),← sq_sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy]
  rw [le_div_iff₀ hx,he,mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((Real.sq_sqrt hx.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg x)
      (le_add_of_nonneg_right (Real.sqrt_nonneg y)) 2)) (sq_nonneg _)

private theorem expand_loss {v u b : ℝ} (hu : 0 ≤ u)
    (hb : 0 < b) (hb' : b ≤ 1) (he : v+b*u ≤ 1) :
    (v + 2*b*u)^2 ≤ v^2 + 4*u := by
  have h₁ := mul_le_of_le_one_left hu hb'
  have h₂ := mul_le_of_le_one_right (mul_nonneg hb.le hu) he
  nlinarith only [h₂,h₁]

private theorem q_diff (hb : 0 < b) (hl : b < a) (ha : a ≤ 1)
    (ht : 0 < t) (ht₁ : t < 1) :
    (q a b t - q a b 1)^2 ≤ (1-t)^2 * ((a-b)^2 + 4*(1-a*t)) := by
  have hp := hb.trans hl
  have hu : 0 ≤ 1-a*t := sub_nonneg.mpr
    ((mul_le_of_le_one_left ht.le ha).trans ht₁.le)
  have hd : 0 ≤ 1-t := (sub_pos.mpr ht₁).le
  have he : a-b + b*(1-a*t) ≤ 1 := by
    nlinarith only [ha,mul_nonneg (mul_nonneg hp.le hb.le) ht.le]
  have hi : 0 ≤ q a b t - q a b 1 := by
    unfold q
    rw [mul_one,mul_one]
    exact sub_nonneg.mpr (mul_le_mul
      (sub_le_sub_left (mul_le_of_le_one_right hp.le ht₁.le) _)
      (sub_le_sub_left (mul_le_of_le_one_right hb.le ht₁.le) _)
      (sub_nonneg.mpr (hl.le.trans ha)) hu)
  have hh : q a b t - q a b 1 ≤ (1-t) * (a-b + 2*b*(1-a*t)) := by
    unfold q
    nlinarith only [mul_nonneg (mul_nonneg hp.le hb.le) (sq_nonneg (1-t))]
  refine (pow_le_pow_left₀ hi hh 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (expand_loss hu hb (hl.le.trans ha) he) (sq_nonneg _)

private theorem split_fraction {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d r c : ℝ) :
    r^2 * (d^2 * (c^2 + 4*u) / (u*v)) =
    4*d^2*(r^2 * ((c/2)^2 / (u*v))) + d^2*(4*r^2/v) := by
  field_simp
  ring

/-- Rationalizing the root leaves the exact coefficient four of the
radial energy. The remaining term is uniformly regular at t = 1. -/
theorem root_point (r : ℝ) (hb : 0 < b) (hl : b < a) (ha : a ≤ 1)
    (ht : 0 < t) (ht₁ : t < 1) :
    (r * Real.sqrt (q a b t) - r * Real.sqrt (q a b 1))^2 ≤
      4*(1-t)^2*(r^2 * (halfSq a b / q a b t)) + (1-t)^2*(4*r^2/(1-b)) := by
  have hq := q_positive hb hl ha ht ht₁
  have hy : 0 ≤ q a b 1 := by
    simp only [q,mul_one]
    exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hl.le.trans ha))
  have h₀ : 0 < 1-b := sub_pos.mpr (hl.trans_le ha)
  have hv : 1-b ≤ 1-b*t := sub_le_sub_left (mul_le_of_le_one_right hb.le ht₁.le) _
  have hu : 0 < 1-a*t := sub_pos.mpr ((mul_le_of_le_one_left ht.le ha).trans_lt ht₁)
  rw [← mul_sub,mul_pow]
  refine (mul_le_mul_of_nonneg_left (sqrt_secant hq hy) (sq_nonneg r)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (q_diff hb hl ha ht ht₁)
    hq.le) (sq_nonneg r)).trans ?_
  have hw := h₀.trans_le hv
  refine le_trans (b:=4*(1-t)^2*(r^2 * (halfSq a b / q a b t)) +
      (1-t)^2*(4*r^2/(1-b*t))) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) h₀ hv) (sq_nonneg _)))
  apply le_of_eq
  exact split_fraction hu hw _ _ _

end Boundary
#print axioms Boundary.root_point
end ADM.Slice.Signed.Band
