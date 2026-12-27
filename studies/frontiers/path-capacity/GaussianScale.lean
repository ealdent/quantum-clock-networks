import Frontiers.path_capacity.extensions.WindowSum

/-! For every narrower Gaussian, moving the nearest pair into a unit interval is at least as profitable relative to the tails as for the critical Gaussian. -/
namespace ClockStationary
open Real Finset
noncomputable section

def kernel (k x : ℝ) := exp (-k*x^2)

theorem decay {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (h : a ≤ |b|) :
    kernel k b ≤ kernel k a := by
  unfold kernel
  rw [exp_le_exp]
  exact mul_le_mul_of_nonpos_left (by simpa using pow_le_pow_left₀ ha h 2) (neg_nonpos.mpr hk)

theorem tilt (k x : ℝ) : kernel k x = G x * kernel (k-2) x := by
  unfold kernel G
  rw [← exp_add]
  congr 1
  ring

theorem scale_gap {k a x : ℝ} (hk : 2 ≤ k) (ha : 0 ≤ a) (hi : a ≤ 1)
    (h : a ≤ |x|) :
    (G a - G x) * kernel (k-2) 1 ≤ kernel k a - kernel k x := by
  rw [tilt k a,tilt k x]
  have p := (radial x).symm.le.trans (down ha h)
  have m := decay (sub_nonneg.mpr hk) ha h
  have z := decay (sub_nonneg.mpr hk) ha (hi.trans (le_abs_self 1))
  linarith only [mul_le_mul_of_nonneg_left m (positive x).le,
    mul_le_mul_of_nonneg_left z (sub_nonneg.mpr p)]

theorem scale_tail {I : Type} {k : ℝ} (hk : 2 ≤ k) (s : Finset I) (x : I → ℝ)
    (p : ∀ i ∈ s, 1 ≤ |x i|) :
    (∑ i ∈ s, kernel k (x i)) ≤ (∑ i ∈ s, G (x i)) * kernel (k-2) 1 := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [tilt]
  exact mul_le_mul_of_nonneg_left
    (decay (sub_nonneg.mpr hk) zero_le_one (p i hi)) (positive _).le

def penalty (s : ℝ) := s/(2*(1+4*s))

theorem compress {a b k : ℝ} (hk : 2 ≤ k) (hab : |a| ≤ |b|) (gap : 1 ≤ |a-b|) :
    ∃ u v, u+v = 1 ∧ ∀ s, 0 ≤ s → 1+s ≤ |a-b| →
      kernel k a + kernel k b + penalty s * kernel (k-2) 1 ≤ kernel k u + kernel k v := by
  let r := |a|+|b|
  have h : 1 ≤ r := gap.trans (abs_sub a b)
  have hr : 0 < r := by linarith
  let u := |a|/r
  let v := |b|/r
  have f : u+v = 1 := by unfold u v; rw [← add_div]; exact div_self hr.ne'
  have t : u ≤ v := div_le_div_of_nonneg_right hab hr.le
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hr.le
  have l : u ≤ |a| := div_le_self (abs_nonneg a) h
  refine ⟨u,v,f,fun s hs d => ?_⟩
  have y : (1+s)*v ≤ |b| := by
    calc
      _ ≤ r*v := mul_le_mul_of_nonneg_right (d.trans (abs_sub a b)) (hu.trans t)
      _ = _ := mul_div_cancel₀ _ hr.ne'
  have hv : 1/2 ≤ v := by linarith
  have m := loss hs hv (by linarith) y
  rw [radial] at m
  have pos : 0 < kernel (k-2) 1 := exp_pos _
  have z := (mul_le_mul_of_nonneg_right m pos.le).trans
    (scale_gap hk (hu.trans t) (by linarith) (div_le_self (abs_nonneg b) h))
  unfold penalty
  linarith only [z,decay (by linarith : 0 ≤ k) hu l]

end
end ClockStationary
