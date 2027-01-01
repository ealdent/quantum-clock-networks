import ModularTime.AreaFollowFloor

/-! Moving matrix element |0⟩⟨1| from the circular-mode pair basis.
The first two probabilities and off-diagonal elements are unnormalized.
n is half the doublet number, so it dominates half the excited mass.
The same inequalities also apply to joint vectors with spectators. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set
set_option maxHeartbeats 1250000

structure Radial (r n x d : ℝ) : Prop where
  occ : ∃ p q a b : ℝ,
    0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ r^2 ∧ r^2-p ≤ 2*n ∧ q ≤ n ∧
    a^2 ≤ p*q ∧ b^2 ≤ p*n ∧
    d = -tilt x*(p-q)+2*√(x^2+1/4)*a+2*tilt x*b

theorem radial_slope {r n x y z d : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) (h : Radial r n x d) :
    tilt y*r^2-(4+2*z)*r*√n ≤ -d := by
  obtain ⟨p,q,a,b,hp,hq,hs,he,h1,h2,h3,h4⟩ := h.occ
  have hf := (tilt_pos x).le
  have hf' : tilt x ≤ 1/2 := (tilt_anti le_rfl hx).trans (by norm_num [tilt])
  have hl : 0 ≤ z := hx.trans (hy.trans hz)
  have hu : √(x^2+1/4) ≤ z+1/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [show x ≤ z from hy.trans hz,hx,hl]⟩
  have ha : a ≤ r*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn]
    exact h2.trans (mul_le_mul (by linarith) h1 hq (sq_nonneg _))
  have hb : b ≤ r*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn]
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  have hc : r^2-p+q ≤ 4*r*√n := by
    rcases le_total r (√n) with ht|ht
    · nlinarith only [hs,hp,mul_le_mul_of_nonneg_left ht hr,sq_nonneg r]
    nlinarith only [he,h1,mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg n),Real.sq_sqrt hn,hn]
  rw [h4]
  linarith only [mul_le_mul_of_nonneg_right (tilt_anti hx hy) (sq_nonneg r),
    mul_le_mul_of_nonneg_left hc hf, mul_le_mul_of_nonneg_left hb hf,
    mul_le_mul_of_nonneg_right hf' (show 0 ≤ r*√n by positivity),
    mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg (x^2+1/4)),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ r*√n by positivity)]

end ModularTime.Gowdy.Follow
