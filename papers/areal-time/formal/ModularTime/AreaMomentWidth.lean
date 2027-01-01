import ModularTime.AreaMomentSupport

/-! A single pair of endpoint observations constrains all targets.
Scale the two error radii together. The exponent at most two makes
this scaling favorable on every shorter interval. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 1650000
variable {a z t A l d x y : ℝ}

def radius (a A l x : ℝ) := √(A+l*x^(1+a))

theorem across (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ radius a (offset a (slope a z) z) (slope a z) t +
        radius a (offset a (slope a z) z) (slope a z) (1-t) := by
  let b := (1-slope a z*gap (1+a) t)/2
  have h := supported_unit ha hz ht
  let A := offset a (slope a z) z
  have h1 : b^2 ≤ A+slope a z*t^(1+a) := by
    apply le_trans _ (add_le_add_right h _)
    unfold b offset gap plus
    exact le_of_eq (by ring)
  have h2 : (1-b)^2 ≤ A+slope a z*(1-t)^(1+a) := by
    apply le_trans _ (add_le_add_right h _)
    unfold b offset gap plus
    exact le_of_eq (by ring)
  unfold radius
  exact (add_sub_cancel b 1).symm.le.trans
    (add_le_add (Real.le_sqrt_of_sq_le h1) (Real.le_sqrt_of_sq_le h2))

theorem zoom (ha : a ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) (hl : 0 ≤ l)
    (hd : d ∈ Ioc (0:ℝ) 1) (hx : 0 ≤ x) :
    d*radius a A l (x/d) ≤ radius a A l x := by
  have h := hd.1
  have h1 : d^2 ≤ d^(1+a) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h hd.2 (by norm_num; linarith only [ha.2])
  have h2 : d^2 ≤ 1 := by simpa using pow_le_pow_left₀ h.le hd.2 2
  unfold radius
  apply (Real.le_sqrt_of_sq_le _)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_add]
  refine add_le_add (mul_le_of_le_one_left hA h2) ?_
  have h3 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg hl (rpow_nonneg (div_nonneg hx h.le) (1+a)))
  apply h3.trans
  rw [div_rpow hx h.le]
  have hd' := rpow_pos_of_pos h (1+a)
  exact le_of_eq (by field_simp)

theorem width (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) (hd : d ≤ 1) (hs : d ≤ x+y) :
    d ≤ radius a (offset a (slope a z) z) (slope a z) x+
      radius a (offset a (slope a z) z) (slope a z) y := by
  have hA := offset_nonneg ha hz
  have hl := (slope_pos ha.1 hz).le
  by_cases h : x+y ≤ 1
  · rcases (add_nonneg hx.1 hy).eq_or_lt with h0 | h0
    · exact (hs.trans h0.symm.le).trans (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    have ht : x/(x+y) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hx.1 h0.le,(div_le_one h0).mpr (le_add_of_nonneg_right hy)⟩
    have h1 := mul_le_mul_of_nonneg_left (across ha hz ht) h0.le
    rw [mul_one,mul_add,show 1-x/(x+y) = y/(x+y) by field_simp; ring] at h1
    exact (hs.trans h1).trans (add_le_add (zoom ha hA hl ⟨h0,h⟩ hx.1) (zoom ha hA hl ⟨h0,h⟩ hy))
  apply (hd.trans (across ha hz hx)).trans
  apply add_le_add le_rfl
  apply sqrt_le_sqrt
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow (sub_nonneg.mpr hx.2)
    (by linarith only [h]) (add_pos one_pos ha.1).le) hl)

end ModularTime.Gowdy.Moment
