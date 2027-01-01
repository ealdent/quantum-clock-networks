import ModularTime.AreaShiftCut

/-! A scalar estimate for the two optimizations. For small h the penalty for
moving t absorbs a term linear in the distance, with a quadratic remainder. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {t z h R u b : ℝ}

theorem transfer (hR : 0 < R) (hu : 0 < u) (ht : u ≤ t) :
    |u/t-u/R| ≤ |t-R|/R := by
  have hp := hu.trans_le ht
  rw [show u/t-u/R=u/t*((R-t)/R) by field_simp,
    abs_mul,abs_of_pos (div_pos hu hp),abs_div,abs_of_pos hR,abs_sub_comm]
  exact mul_le_of_le_one_left (by positivity) (share hu ht).2

theorem absorb (hR : 0 < R) (hh : 0 ≤ h) (hs : 4*h ≤ R)
    (hz : |z-R| ≤ h) (ht : 0 < t) :
    h*|t-R|/R ≤ (t-z)^2/(2*t) + 3*h^2/R := by
  have h1 : |t-R| ≤ |t-z|+h := (abs_sub_le t z R).trans (by gcongr)
  have h2 : h*|t-z|/R ≤ (t-z)^2/(2*t) + 2*h^2/R := by
    rcases le_total t (4*R) with hsmall|hbig
    · have ha := mul_nonneg ht.le (sq_nonneg (|t-z|-4*h))
      have hb := mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg |t-z|)
      rw [show (t-z)^2=|t-z|^2 from (sq_abs _).symm]
      field_simp
      linarith only [ha,hb]
    have hl : t/2 ≤ t-z := by linarith only [hbig,(abs_le.mp hz).2,hs,hR]
    have hn : 0 ≤ t-z := by linarith
    rw [abs_of_nonneg hn]
    apply le_add_of_le_of_nonneg _ (by positivity)
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg ht.le hn),
      mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hR.le hn)]
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hh) hR.le
  calc
    _ ≤ h*|t-z|/R+h^2/R := h3.trans_eq (by ring)
    _ ≤ _ := (add_le_add h2 (le_refl (h^2/R))).trans (le_of_eq (by ring))

theorem back (hR : 0 < R) (hu : 0 < u) (hl : u ≤ R) (h b : ℝ) :
    h*|u-b|/R ≤ (u-b)^2/(2*u) + h^2/(2*R) := by
  rw [show (u-b)^2=|u-b|^2 from (sq_abs _).symm]
  field_simp
  linarith only [sq_nonneg (|u-b|-h),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg |u-b|),
    mul_nonneg hu.le (sq_nonneg (|u-b|-h))]

end ModularTime.Gowdy.HistoryReader.Shift
