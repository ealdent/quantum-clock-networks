import ModularTime.AreaRapidity
import ModularTime.AreaDilation

/-! For a known raw momentum and an instantaneous reference the
rapidity curve is increasing and concave on nonnegative inverse areas.
The argument u below is the reciprocal of twice the frequency. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Set Cov
set_option maxHeartbeats 950000

def scaleCross (z : ℝ) := z / width z
def curve (u x : ℝ) := rapidity (scaleCross (u*x))
def speed (u x : ℝ) := u / (width (scaleCross (u*x)) * width (u*x)^3)

theorem raw_cross (x y : ℝ) :
    sinh (curve (y/2) x) = x*y/(2*Dilation.rate x y) := by
  unfold curve
  rw [sinh_rapidity]
  have he : width (y/2*x) = Dilation.rate x y := by
    unfold Dilation.rate width
    congr 1
    ring
  unfold scaleCross
  rw [he]
  ring

theorem width_deriv (x : ℝ) : HasDerivAt width (x/width x) x := by
  have h : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add 1
  convert h.sqrt (show 1+x^2 ≠ 0 by positivity) using 1
  unfold width
  ring

theorem rapidity_deriv (x : ℝ) : HasDerivAt rapidity (1/width x) x := by
  have hp := width_pos x
  have he := pos_plus x
  convert ((hasDerivAt_id' x).add (width_deriv x)).log he.ne' using 1
  simp only [Pi.add_apply]
  field_simp
  ring

theorem cross_deriv (x : ℝ) : HasDerivAt scaleCross (1/width x^3) x := by
  have hp := width_pos x
  convert (hasDerivAt_id' x).div (width_deriv x) hp.ne' using 1
  field_simp
  linarith only [width_sq x]

theorem curve_deriv (u x : ℝ) : HasDerivAt (curve u) (speed u x) x := by
  have h := ((rapidity_deriv _).comp (u*x) (cross_deriv (u*x))).comp x
    ((hasDerivAt_id' x).const_mul u)
  convert h using 1
  unfold speed
  ring

theorem speed_pos {u : ℝ} (hu : 0 < u) (x : ℝ) : 0 < speed u x :=
  div_pos hu (mul_pos (width_pos _) (pow_pos (width_pos _) _))

theorem width_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : width x ≤ width y :=
  Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hx h _))

theorem cross_strict : StrictMono scaleCross := by
  intro x y h
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope scaleCross (fun z => 1/width z^3) h
    (fun t _ => (cross_deriv t).continuousAt.continuousWithinAt) (fun t _ => cross_deriv t)
  have hp := width_pos c
  rw [eq_div_iff (sub_pos.mpr h).ne'] at hc
  exact sub_pos.mp (hc ▸ (mul_pos (by positivity : 0 < 1/width c^3) (sub_pos.mpr h)))

theorem curve_strict {u : ℝ} (hu : 0 < u) : StrictMono (curve u) := by
  intro x y h
  rw [← Real.sinh_lt_sinh,curve,curve,sinh_rapidity,sinh_rapidity]
  exact cross_strict (mul_lt_mul_of_pos_left h hu)

theorem speed_anti {u x y : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (h : x ≤ y) :
    speed u y ≤ speed u x := by
  have hx' := mul_nonneg hu.le hx
  have h' := mul_le_mul_of_nonneg_left h hu.le
  have hw := width_mono hx' h'
  have hs := width_mono (div_nonneg hx' (width_pos _).le) (cross_strict.monotone h')
  exact div_le_div_of_nonneg_left hu.le (mul_pos (width_pos _) (pow_pos (width_pos _) _))
    (mul_le_mul hs (pow_le_pow_left₀ (width_pos _).le hw _) (pow_pos (width_pos _) _).le
      (width_pos _).le)

end ModularTime.Gowdy.Shared
