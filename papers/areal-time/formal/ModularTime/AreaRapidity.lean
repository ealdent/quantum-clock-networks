import ModularTime.AreaProxy

/-! Rapidity coordinate on the reciprocal scale orbit. The square
root of the common price is bounded by the half sum of the two
square roots of excesses at any shared observation. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 800000

def rapidity (x : ℝ) := log (x + width x)
def rootGap (x : ℝ) := 2*sinh (x/4)
def excess (x y : ℝ) := rootGap (2*(x-y)) ^ 2

theorem pos_plus (x : ℝ) : 0 < x + width x := by
  have hw := width_pos x
  by_contra! hn
  have hs := pow_le_pow_left₀ hw.le (show width x ≤ -x by linarith) 2
  rw [width_sq] at hs
  linarith

theorem sinh_rapidity (x : ℝ) : sinh (rapidity x) = x := by
  unfold rapidity
  rw [Real.sinh_log (pos_plus _)]
  have h := pos_plus x
  field_simp
  linarith only [width_sq x]

theorem rapidity_sinh (x : ℝ) : rapidity (sinh x) = x :=
  Real.sinh_injective (sinh_rapidity _)

theorem width_sinh (x : ℝ) : width (sinh x) = cosh x := by
  unfold width
  rw [add_comm,← Real.cosh_sq,Real.sqrt_sq (cosh_pos _).le]

theorem rootGap_sq (x : ℝ) : rootGap x^2 = 2*(cosh (x/2)-1) := by
  unfold rootGap
  rw [show x/2=2*(x/4) by ring,Real.cosh_two_mul]
  linarith only [Real.cosh_sq_sub_sinh_sq (x/4)]

theorem proxy_sinh (x y : ℝ) :
    proxy (sinh x) (sinh y) = excess x y := by
  rw [proxy,axis_gap,width_sinh,width_sinh,excess,rootGap_sq,
    show 2*(x-y)/2=x-y by ring,Real.cosh_sub]
  ring

theorem price_sinh (x y : ℝ) :
    (axis (sinh x)).price (axis (sinh y)) = rootGap (x-y)^2 := by
  unfold price
  rw [← proxy,proxy_sinh,excess,rootGap_sq,rootGap_sq,
    show 2*(x-y)/2=x-y by ring]
  have he : 4 + 2*(cosh (x-y)-1) = (2*cosh ((x-y)/2))^2 := by
    conv_lhs => rw [show x-y=2*((x-y)/2) by ring,Real.cosh_two_mul]
    linarith only [Real.cosh_sq_sub_sinh_sq ((x-y)/2)]
  rw [he,Real.sqrt_sq (by have := cosh_pos ((x-y)/2); positivity)]
  ring

theorem middle_excess (x y : ℝ) :
    excess x ((x+y)/2) = rootGap (x-y)^2 ∧
    excess y ((x+y)/2) = rootGap (x-y)^2 := by
  unfold excess
  rw [show 2*(x-(x+y)/2) = x-y by ring,show 2*(y-(x+y)/2) = -(x-y) by ring]
  unfold rootGap
  rw [neg_div,Real.sinh_neg]
  constructor <;> ring

theorem abs_gap (x : ℝ) : |rootGap x| = rootGap |x| := by
  unfold rootGap
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Real.abs_sinh,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem pair_root (x y a : ℝ) :
    2*|rootGap (x-y)| ≤ √(excess x a) + √(excess y a) := by
  have h (u v : ℝ) :
      rootGap (u+v) + rootGap (u-v) = 2*rootGap u * cosh (v/4) := by
    unfold rootGap
    rw [add_div,sub_div,Real.sinh_add,Real.sinh_sub]
    ring
  have he := h (x-y) (x+y-2*a)
  rw [show x-y+(x+y-2*a) = 2*(x-a) by ring,
    show x-y-(x+y-2*a) = -(2*(y-a)) by ring] at he
  have ht := abs_add_le (rootGap (2*(x-a))) (rootGap (-(2*(y-a))))
  rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (cosh_pos _),abs_gap (-(2*(y-a))),abs_neg,← abs_gap] at ht
  rw [excess,excess,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  exact (le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _)).trans ht

end ModularTime.Gowdy.Cov
