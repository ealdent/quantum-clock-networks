import SliceSignedBoundaryCauchy

/-! # Pointwise cancellation in the signed radial test -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

namespace Boundary
variable {a b t : ℝ}

/-- An affine majorant retains a strict loss away from the leading endpoint. -/
private theorem affine_loss {u d : ℝ} (hd : 0 ≤ d) (hu : d ≤ u) (h₁ : u ≤ 1) :
    d^2 ≤ u^2 * (1 - (u-d)) := by
  have hu' := hd.trans hu
  calc
    _ ≤ u*d := by rw [sq]; exact mul_le_mul_of_nonneg_right hu hd
    _ ≤ _ := by
      nlinarith only [mul_nonneg (mul_nonneg hu' (sub_nonneg.mpr hu)) (sub_nonneg.mpr h₁)]

theorem q_positive (_hb : 0 < b) (hl : b < a) (ha : a ≤ 1)
    (ht : 0 < t) (ht₁ : t < 1) : 0 < q a b t :=
  mul_pos (sub_pos.mpr ((mul_le_of_le_one_left ht.le ha).trans_lt ht₁))
    (sub_pos.mpr ((mul_le_of_le_one_left ht.le (hl.le.trans ha)).trans_lt ht₁))

private theorem fraction_sq (hb : 0 < b) (hl : b < a) (ha : a ≤ 1)
    (ht : 0 < t) (ht₁ : t < 1) :
    ((1-t)*(a-b)/q a b t)^2 ≤ 1-t*(1-a) := by
  have hd := sub_pos.mpr ht₁
  have hu : 1-t ≤ 1-a*t := sub_le_sub_left (mul_le_of_le_one_left ht.le ha) _
  have hu' := hd.trans_le hu
  have hv : a-b ≤ 1-b*t := sub_le_sub ha (mul_le_of_le_one_right hb.le ht₁.le)
  have he : (1-t)*(a-b)/q a b t ≤ (1-t)/(1-a*t) := by
    rw [q,← div_mul_div_comm]
    exact mul_le_of_le_one_right (div_nonneg hd.le hu'.le)
      ((div_le_one ((sub_pos.mpr hl).trans_le hv)).mpr hv)
  apply le_trans (pow_le_pow_left₀
    (div_nonneg (mul_nonneg hd.le (sub_pos.mpr hl).le) (q_positive hb hl ha ht ht₁).le) he 2)
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos hu')]
  have hj := affine_loss hd.le hu (sub_le_self _ (mul_nonneg (hb.trans hl).le ht.le))
  convert hj using 1
  ring

/-- The radial row in the second slot may be signed. Its square is
dominated by the positive third row times the affine loss. -/
theorem radial_point (r : ℝ) (hb : 0 < b) (hl : b < a) (ha : a ≤ 1)
    (ht : 0 < t) (ht₁ : t < 1) :
    (2*(1-t) * (r * (halfSq a b / (Real.sqrt (q a b t))^3)))^2 ≤
      (r^2 * (halfSq a b / q a b t)) * (1-t*(1-a)) := by
  have hq := q_positive hb hl ha ht ht₁
  have hs : 0 ≤ halfSq a b := by unfold halfSq; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (fraction_sq hb hl ha ht ht₁)
    (mul_nonneg (sq_nonneg r) (div_nonneg hs hq.le)))
  apply le_of_eq
  rw [mul_pow,mul_pow r,div_pow (halfSq a b),← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt hq.le]
  unfold halfSq
  field_simp

end Boundary
#print axioms Boundary.radial_point
end ADM.Slice.Signed.Band
