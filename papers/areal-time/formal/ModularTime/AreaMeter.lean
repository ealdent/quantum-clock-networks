import ModularTime.AreaGain

/-! A two-outcome meter with conditional probability v/(u+v) for powers u and v.
The smooth probability is a uniform mixture of comparisons. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set MeasureTheory
variable {r s u v h x y L a b d : ℝ}

theorem meter_threshold (hu : 0 < u) (hv : 0 < v) (z : ℝ) :
    z*u ≤ (1-z)*v ↔ z ≤ v/(u+v) := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro he <;> linarith

/-- Unitary rotation acting on the two real pointer amplitudes. -/
theorem pointer_norm (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v) (A B : ℝ) :
    ((√u*A - √v*B) / √(u+v))^2 + ((√v*A + √u*B) / √(u+v))^2 = A^2+B^2 := by
  rw [div_pow,div_pow, ← add_div,Real.sq_sqrt hp.le,div_eq_iff hp.ne']
  linear_combination (A^2+B^2)*(Real.sq_sqrt hu) + (A^2+B^2)*(Real.sq_sqrt hv)

def mix (r s a b z : ℝ) := odds (r*(1-z)) (s*z) a b
def avg (r s a b : ℝ) := ∫ z in (0:ℝ)..1, mix r s a b z
def meter (h x : ℝ) := avg (freq h x) (freq (h/2) x) 1 1

theorem integrable (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (mix r s a b) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold mix odds
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro z hz
  change r*(1-z)*b+s*z*a ≠ 0
  obtain ⟨hz0,hz1⟩ := hz
  rcases eq_or_lt_of_le hz0 with hz | hz
  · subst z; simp [hr.ne',hb.ne']
  · have := sub_nonneg.mpr hz1
    positivity

theorem meter_bias (hr : 0 < r) (hs : 0 < s) (ha : |a - 1| ≤ d) (hb : |b - 1| ≤ d)
    (hd : d ≤ 1/2) : |avg r s a b - avg r s 1 1| ≤ d := by
  have ha0 : 0 < a := by linarith [(abs_le.mp ha).1]
  have hb0 : 0 < b := by linarith [(abs_le.mp hb).1]
  unfold avg
  rw [← intervalIntegral.integral_sub (integrable hr hs ha0 hb0)
    (integrable hr hs zero_lt_one zero_lt_one), ← Real.norm_eq_abs]
  have aux (z : ℝ) (hz : z ∈ uIoc (0:ℝ) 1) :
      ‖mix r s a b z - mix r s 1 1 z‖ ≤ d := by
    rw [uIoc_of_le zero_le_one] at hz
    obtain ⟨hz0,hz1⟩ := hz
    rw [Real.norm_eq_abs]
    rcases lt_or_eq_of_le hz1 with hz | hz
    · have := tolerance (mul_pos hr (sub_pos.mpr hz)) (mul_pos hs hz0) ha hb hd
      simpa only [mix,odds,mul_one] using this
    · subst z
      simpa [mix,odds] using (abs_nonneg _).trans ha
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const aux

private theorem sandwich (hr : 1 ≤ r) (hs : 1 ≤ s) (hR : r ≤ L) (hS : s ≤ L)
    (hz : u ∈ Icc (0:ℝ) 1) : 1 ≤ r*(1-u)+s*u ∧ r*(1-u)+s*u ≤ L := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hs) hz.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hS) hz.1]

theorem mix_lower (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) (hh : h ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (u*(1-u)) * (3*h^2*(y-x)/(32*(freq 1 L)^4)) ≤
    mix (freq h y) (freq (h/2) y) 1 1 u - mix (freq h x) (freq (h/2) x) 1 1 u := by
  have h0 := hx.trans hxy
  have h2 : h/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hx1 := cap hx (hxy.trans hy) hh
  have hx2 := cap hx (hxy.trans hy) h2
  have hy1 := cap h0 hy hh
  have hy2 := cap h0 hy h2
  have a := pos h hx
  have b := pos (h/2) hx
  have c := pos h h0
  have d := pos (h/2) h0
  have R := pos 1 (h0.trans hy)
  obtain ⟨Ax,Bx⟩ := sandwich (one h hx) (one (h/2) hx) hx1 hx2 hu
  obtain ⟨Ay,By⟩ := sandwich (one h h0) (one (h/2) h0) hy1 hy2 hu
  have px := zero_lt_one.trans_le Ax
  have py := zero_lt_one.trans_le Ay
  have hh1 : (freq h y * freq (h/2) x - freq h x * freq (h/2) y) *
      (freq h y * freq (h/2) x + freq h x * freq (h/2) y) = 3*h^2*(y-x)/16 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, mul_pow, sq _ hx, sq _ h0, sq _ hx, sq _ h0]
    ring
  have he : 3*h^2*(y-x)/(32*(freq 1 L)^4) ≤
      (freq h y * freq (h/2) x - freq h x * freq (h/2) y) /
      ((freq h y*(1-u)+freq (h/2) y*u)*(freq h x*(1-u)+freq (h/2) x*u)) := by
    have hc : 0 < freq h y * freq (h/2) x + freq h x * freq (h/2) y := by positivity
    conv_rhs => rw [← mul_div_mul_right _ _ hc.ne',hh1, div_div]
    have := sub_nonneg.mpr hxy
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc
      _ ≤ 16 * (freq 1 L * freq 1 L * (freq 1 L * freq 1 L + freq 1 L * freq 1 L)) :=
        by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))).trans_eq ?_
  simp only [mix,odds,mul_one]
  rw [div_sub_div _ _ py.ne' px.ne',← mul_div_assoc]
  congr 1
  ring

/-- The smooth meter keeps two thirds of the sharp comparator's certified slope. -/
theorem meter_lower (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) (hh : h ∈ Icc (0:ℝ) 1) :
    h^2 * (y-x) / (64 * (freq 1 L)^4) ≤ meter h y - meter h x := by
  have ix := integrable (pos h hx) (pos (h/2) hx) zero_lt_one zero_lt_one
  have iy := integrable (pos h (hx.trans hxy)) (pos (h/2) (hx.trans hxy)) zero_lt_one zero_lt_one
  have aux : (∫ z : ℝ in (0:ℝ)..1, z*(1-z)) = 1/6 := by
    simp_rw [show ∀ z : ℝ, z*(1-z) = z^1-z^2 from fun z => by ring]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
    norm_num
  unfold meter avg
  rw [← intervalIntegral.integral_sub iy ix]
  refine le_trans ?_ (intervalIntegral.integral_mono_on zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop) (iy.sub ix) (fun z hz =>
      mix_lower hx hxy hy hh hz))
  rw [intervalIntegral.integral_mul_const,aux]
  exact le_of_eq (by ring)

end ModularTime.Gowdy.Pair
