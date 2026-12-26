import ClockFlow.WeakSamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The odd spectral probe is D times the sine divided by frequency.
Its value at length one can only occupy the threshold eigenspace
when the even inequality is saturated. -/
noncomputable section
namespace ClockFlow.Waves
open Real Module Interval Support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s a b : ℝ}

theorem threshold_multiplier (s x k : ℝ) :
    (1-cos (x*k))^2 * (k^2+s^2) ≤ (4+s^2*x^2)*k^2 := by
  have h : (1-cos (x*k))^2 ≤ 4 := by
    nlinarith [neg_one_le_cos (x*k),cos_le_one (x*k)]
  have d : (1-cos (x*k))^2 ≤ (x*k)^2 := by
    let u := x*k/2
    have y := cos_two_mul u
    rw [show 2*u=x*k by unfold u; ring] at y
    have z : (1-cos (x*k))^2 ≤ 2*(1-cos (x*k)) := by
      nlinarith [neg_one_le_cos (x*k),cos_le_one (x*k)]
    have t : sin u ^2 ≤ (x*k/2)^2 := sin_sq_le_sq
    linarith [cos_sq_add_sin_sq u]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg k),
    mul_le_mul_of_nonneg_right d (sq_nonneg s)]

structure OddFilter (C : Family E) (s : ℝ) where
  J : ℝ → End ℝ E
  neg : ∀ t u, J (-t) u = -J t u
  add : ∀ t x u, (2:ℝ) • C.op x (J t u) = J (t+x) u + J (t-x) u
  threshold : ∀ w u (a : ℝ), (∀ x, C.op x w = cosh (s*x) • w) → C.safe (u-a • w) →
    ∀ x, ‖C.op x (J 1 u)-J 1 u‖^2 ≤
      (4+s^2*x^2)*(‖u-a • w‖^2-‖C.op 1 (u-a • w)‖^2)
  kills : ∀ w, (∀ x, C.op x w = cosh (s*x) • w) →
    ∀ t u, inner ℝ (J t u) w = 0

namespace OddFilter
variable {p : Pair E s a b} (F : OddFilter p.C s)

theorem fixed (sat : shortfall s a b = 0) (x : ℝ) : p.C.op x (F.J 1 p.u) = F.J 1 p.u := by
  have k := p.equality
  rw [sat,mul_zero] at k
  have l : p.loss = 0 := by
    have d := mul_nonneg (sq_nonneg (cosh s)) p.loss_nonneg
    exact (mul_eq_zero.mp (show cosh s^2*p.loss = 0 from
      by linarith [sq_nonneg ‖p.remainder‖])).resolve_left (pow_ne_zero 2 (cosh_pos _).ne')
  have h := F.threshold p.w p.u a p.base p.safe x
  rw [← Pair.loss,l,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

theorem reflected (sat : shortfall s a b = 0) (v : E) (x : ℝ) :
    inner ℝ (F.J (2-x) p.u) v + inner ℝ (F.J x p.u) v = 2*inner ℝ (F.J 1 p.u) v := by
  have k := F.add 1 (1-x) p.u
  rw [F.fixed sat,show 1+(1-x)=2-x by ring,show 1-(1-x)=x by ring] at k
  rw [← inner_add_left,← k,real_inner_smul_left]

end OddFilter
end ClockFlow.Waves
