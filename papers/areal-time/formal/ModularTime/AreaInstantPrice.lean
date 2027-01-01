import ModularTime.AreaInstantCurve

/-! A fixed inverse-area separation costs least at the upper
endpoint. Its price is convex as a function of squared separation,
expressed here as a family of supporting lines. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Set Cov
set_option maxHeartbeats 950000

def endGap (u H d : ℝ) := rootGap (curve u H-curve u (H-d))
def endSlope (u H d : ℝ) :=
  cosh ((curve u H-curve u (H-d))/4)*speed u (H-d)/2

theorem end_deriv (u H x : ℝ) :
    HasDerivAt (endGap u H) (endSlope u H x) x := by
  have h := (curve_deriv u (H-x)).comp x ((hasDerivAt_id' x).const_sub H)
  convert (((h.const_sub (curve u H)).div_const 4).sinh.const_mul 2) using 1
  simp only [endSlope,Function.comp_apply]
  ring

variable {u H d x y : ℝ}

theorem least_at_end (hu : 0 < u) (hx : 0 ≤ x) (hy : x ≤ y) (hh : y ≤ H) :
    endGap u H (y-x) ≤ rootGap (curve u y-curve u x) := by
  let f (z : ℝ) := curve u z - curve u (z+(y-x))
  have hd (z : ℝ) : HasDerivAt f (speed u z-speed u (z+(y-x))*1) z :=
    (curve_deriv u z).sub ((curve_deriv u _).comp z ((hasDerivAt_id' z).add_const _))
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => (hd z).hasDerivWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [mul_one]
    exact sub_nonneg.mpr (speed_anti hu hz' (by linarith))
  have he := hm (show x ∈ Ici (0:ℝ) from hx) (show H-(y-x) ∈ Ici (0:ℝ) from by
    rw [mem_Ici]; linarith) (by linarith)
  unfold f at he
  rw [show x+(y-x)=y by ring,sub_add_cancel] at he
  unfold endGap rootGap
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith only [he])) (by norm_num)

theorem endSlope_mono (hu : 0 < u) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ H) :
    endSlope u H x ≤ endSlope u H y := by
  have hm := (curve_strict hu).monotone
  have h₁ := hm (show H-y ≤ H-x by linarith)
  have h₂ := hm (show H-x ≤ H by linarith)
  have hc : cosh ((curve u H-curve u (H-x))/4) ≤ cosh ((curve u H-curve u (H-y))/4) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg (by linarith : 0 ≤ (curve u H-curve u (H-x))/4)]
    exact le_trans (by linarith) (le_abs_self _)
  unfold endSlope
  exact div_le_div_of_nonneg_right (mul_le_mul hc
    (speed_anti hu (sub_nonneg.mpr hy) (by linarith)) (speed_pos hu _).le
      (cosh_pos _).le) (by norm_num)

theorem end_tangent (hu : 0 < u) (hd : d ∈ Icc 0 H) (hx : x ∈ Icc 0 H) :
    endGap u H d + endSlope u H d*(x-d) ≤ endGap u H x := by
  have sec (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope (endGap u H) (endSlope u H)
    h (fun t _ => (end_deriv u H t).continuousAt.continuousWithinAt) (fun t _ => end_deriv u H t)
  rcases lt_trichotomy d x with h|h|h
  · obtain ⟨c,hc,hc'⟩ := sec d x h
    have hh := endSlope_mono hu hd.1 hc.1.le (hc.2.le.trans hx.2)
    rw [hc',le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]
  · simp [h]
  · obtain ⟨c,hc,hc'⟩ := sec x d h
    have hh := endSlope_mono hu (hx.1.trans hc.1.le) hc.2.le hd.2
    rw [hc',div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]

/-- Squaring both the argument and the positive response preserves
the supporting inequality. -/
theorem square_line {g t b : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (ht : g ≤ t*d) (hb : g + t*(x-d) ≤ b) :
    g^2 + g*t/d*(x^2-d^2) ≤ b^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  have hh : d^2*(g^2 + g*t/d*(x^2-d^2)) =
      2*g*x*d*(g+t*(x-d)) - (g*x)^2 - g*(t*d-g)*(x-d)^2 := by field_simp; ring
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*g*x*d),
    sq_nonneg (b*d-g*x),mul_nonneg (mul_nonneg hg (sub_nonneg.mpr ht)) (sq_nonneg (x-d))]

def endRate (u H d : ℝ) := endGap u H d * endSlope u H d / d

theorem end_pos (hu : 0 < u) (hd : 0 < d) : 0 < endGap u H d :=
  mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (div_pos
    (sub_pos.mpr (curve_strict hu (by linarith : H-d < H))) (by norm_num)))

theorem endRate_pos (hu : 0 < u) (hd : 0 < d) : 0 < endRate u H d :=
  div_pos (mul_pos (end_pos hu hd) (div_pos (mul_pos (cosh_pos _) (speed_pos hu _))
    (by norm_num))) hd

theorem price_line (hu : 0 < u) (hd : 0 < d) (hh : d ≤ H)
    (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ H) :
    endGap u H d ^ 2 + endRate u H d * ((y-x)^2-d^2) ≤
      rootGap (curve u y - curve u x)^2 := by
  have h0 := end_tangent hu ⟨hd.le,hh⟩ ⟨le_rfl,hd.le.trans hh⟩
  have hz : endGap u H 0 = 0 := by simp [endGap,rootGap]
  rw [hz] at h0
  exact square_line hd (sub_nonneg.mpr hy) (end_pos hu hd).le (by linarith only [h0])
    ((end_tangent hu ⟨hd.le,hh⟩ ⟨sub_nonneg.mpr hy,by linarith⟩).trans
      (least_at_end hu hx hy hy'))

end ModularTime.Gowdy.Shared
