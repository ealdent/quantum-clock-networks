import SliceSignedSelectBase

/-! # Plane Gram determinant and the supporting linear functional -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Set
open scoped Topology
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    (m : Mean Ω) (c : (ℝ × ℝ) →L[ℝ] C(Ω,ℝ))
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] C(Ω,ℝ))

namespace Selection

private theorem transverse {v w : ℝ × ℝ} (hi : v.1*w.2 - v.2*w.1 ≠ 0)
    {x y : ℝ} (hy : y ≠ 0) : x • v + y • w ≠ 0 := by
  intro he
  have ha : x*v.1 + y*w.1 = 0 := congrArg Prod.fst he
  have hb : x*v.2 + y*w.2 = 0 := congrArg Prod.snd he
  apply mul_ne_zero hy hi
  linear_combination v.1 * hb - v.2 * ha

variable (hs : ∀ v w ξ, M v w ξ = M w v ξ)
    (hp : ∀ v, v ≠ 0 → ∀ ξ, 0 < M v v ξ)
    {v w : ℝ × ℝ}

include hs in
theorem expand (v w : ℝ × ℝ) (x y : ℝ) (ξ : Ω) :
    M (x • v + y • w) (x • v + y • w) ξ =
      x^2 * M v v ξ + 2*x*y * M v w ξ + y^2 * M w w ξ := by
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [hs w v]
  ring

include hs hp in
theorem gram (hi : v.1*w.2 - v.2*w.1 ≠ 0) (ξ : Ω) :
    0 < M v v ξ * M w w ξ - (M v w ξ)^2 := by
  have h := hp v (indep_ne hi).1 ξ
  have hq := hp _ (transverse hi (x:=-M v w ξ) h.ne') ξ
  rw [expand M hs] at hq
  apply pos_of_mul_pos_right _ h.le
  refine hq.trans_eq ?_
  ring

private theorem support_bound {s g u : ℝ} (hh : 0 < s) (hd : 0 < s*u-g^2) (x y : ℝ) :
    x * Real.sqrt s + y * (g / Real.sqrt s) ≤
      Real.sqrt (x^2*s + 2*x*y*g + y^2*u) := by
  apply Real.le_sqrt_of_sq_le
  have ht := Real.sq_sqrt hh.le
  have hx : Real.sqrt s * (x * Real.sqrt s + y * (g / Real.sqrt s)) = x*s + y*g := by
    rw [mul_add,← mul_assoc,mul_comm (Real.sqrt s) x,mul_assoc,← pow_two,ht,
      mul_left_comm (Real.sqrt s) y,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
  apply le_of_mul_le_mul_left _ hh
  calc
    _ = (x*s + y*g)^2 := by rw [← hx,mul_pow,ht]
    _ ≤ (x*s + y*g)^2 + (s*u-g^2)*y^2 :=
      le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
    _ = _ := by ring

include hs hp in
theorem supporting (hi : v.1*w.2 - v.2*w.1 ≠ 0) (ξ : Ω) (x y : ℝ) :
    x * (c v ξ + Real.sqrt (M v v ξ)) + y * (c w ξ + M v w ξ / Real.sqrt (M v v ξ)) ≤
      c (x • v + y • w) ξ + Real.sqrt (M (x • v + y • w) (x • v + y • w) ξ) := by
  rw [expand M hs,map_add,map_smul,map_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  linarith only [support_bound (hp _ (indep_ne hi).1 ξ) (gram M hs hp hi ξ) x y]

/-- Test the majorant at the normalized coefficient vector. -/
theorem circle_bound {r a b : ℝ}
    (h : ∀ x y : ℝ, x^2 + y^2 = 1 → x*a + y*b ≤ r) :
    a^2 + b^2 ≤ r^2 := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) with hz|hz
  · exact hz.ge.trans (sq_nonneg _)
  let d := Real.sqrt (a^2+b^2)
  have h0 : 0 < d := Real.sqrt_pos.mpr hz
  have he : d^2 = a^2+b^2 := Real.sq_sqrt hz.le
  have hi : (a/d)^2+(b/d)^2=1 := by
    rw [div_pow,div_pow,← add_div,← he,div_self (pow_ne_zero _ h0.ne')]
  have hk : a/d*a + b/d*b = d := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← pow_two,← pow_two,← he,
      pow_two,mul_div_cancel_right₀ _ h0.ne']
  have hd : d ≤ r := hk.symm.trans_le (h _ _ hi)
  exact he.symm.trans_le (pow_le_pow_left₀ h0.le hd 2)

#print axioms gram
#print axioms supporting
#print axioms circle_bound
end Selection
end ADM.Slice.Signed
