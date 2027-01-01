import ModularTime.AreaGeometry

/-! Determinant price of a pure two-reading clock. The affine support
is tight precisely on one ray. No differentiability at an endpoint
or nondegenerate pure-state decomposition is required. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Set
set_option maxHeartbeats 1150000

def off (q : ℝ) := √(q*(1-q))
def line (k l q : ℝ) := k*q+l*(1-q)
def radius (d s x : ℝ) := √(s^2+d*x^2)
def price (k l d q x : ℝ) := 2*(radius d (line k l q) x-line k l q)

variable {k l d a q x y t s : ℝ}

theorem off_eq (hq : q ∈ Icc (0:ℝ) 1) : off q ^ 2 = q*(1-q) :=
  Real.sq_sqrt (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))

theorem line_pos (hk : 0 < k) (hl : 0 < l) (hq : q ∈ Icc (0:ℝ) 1) :
    0 < line k l q := by
  rcases hq.1.eq_or_lt with h|h
  · rw [← h]
    simpa [line] using hl
  exact add_pos_of_pos_of_nonneg (mul_pos hk h) (mul_nonneg hl.le (sub_nonneg.mpr hq.2))

theorem radius_sq (hd : 0 ≤ d) (s x : ℝ) :
    radius d s x ^ 2 = s^2+d*x^2 := Real.sq_sqrt (by positivity)

theorem radius_pos (hd : 0 ≤ d) (hs : 0 < s) (x : ℝ) :
    0 < radius d s x := by unfold radius;positivity

theorem remainder (hd : 0 ≤ d) (s t x y : ℝ) :
    (radius d s x*radius d t y)^2-(s*t+d*x*y)^2 = d*(s*y-t*x)^2 := by
  rw [mul_pow,radius_sq hd,radius_sq hd]
  ring

theorem support (hd : 0 ≤ d) (s t x y : ℝ) :
    s*t+d*x*y ≤ radius d s x*radius d t y := by
  apply le_of_sq_le_sq _ (by unfold radius;positivity)
  linarith only [remainder hd s t x y,mul_nonneg hd (sq_nonneg (s*y-t*x))]

theorem support_iff (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s*t+d*x*y = radius d s x*radius d t y ↔ s*y = t*x := by
  have hr := remainder hd.le s t x y
  constructor
  · intro h
    rw [h,sub_self] at hr
    have he := (mul_eq_zero.mp hr.symm).resolve_left hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  intro h
  rw [h,sub_self] at hr
  have h1 := support hd.le s t x y
  exact le_antisymm h1 (le_of_sq_le_sq (by linarith only [hr]) (by positivity))

theorem price_on_ray (hd : 0 < d) (hk : 0 < k) (hl : 0 < l)
    (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hr : line k l a*off q = line k l q*x) :
    line k l a*price k l d q (off q) = line k l q*price k l d a x := by
  have hs := line_pos hk hl ha
  have ht := line_pos hk hl hq
  have hy : 0 ≤ off q := Real.sqrt_nonneg _
  have h := (support_iff hd hs ht hx hy).mpr hr
  have hh : line k l a*radius d (line k l q) (off q) = line k l q*radius d (line k l a) x := by
    apply mul_left_cancel₀ (radius_pos hd.le hs x).ne'
    linear_combination -(line k l a)*h - (line k l q)*(radius_sq hd.le (line k l a) x) + d*x*hr
  unfold price
  linarith only [hh]

end ModularTime.Gowdy.ClockRoof
