import ModularTime.GowDrift

/-! Relative variation on a finite interval with either ordering of the endpoints. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Moments

theorem slab_variation {s t L : ℝ} {F G : ℝ → ℝ}
    (hder : ∀ z ∈ slab s t, HasDerivAt F (G z) z)
    (hnn : ∀ z ∈ slab s t, 0 ≤ F z)
    (hb : ∀ z ∈ slab s t, ‖G z‖ ≤ L*F z)
    (hL : 0 ≤ L) (hsmall : L*|t-s| ≤ 1/2) :
    |F t-F s| ≤ 2*L*|t-s| * F s := by
  have cont : ContinuousOn F (slab s t) :=
    fun z hz => (hder z hz).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,left_end s t⟩ cont
  have hn := hnn z hz
  have bound (x : ℝ) (hx : x ∈ slab s t) :
      |F x-F s| ≤ L*|t-s| * F z := by
    have aux (u : ℝ) (hu : u ∈ slab s t) : ‖G u‖ ≤ L*F z :=
      (hb u hu).trans (mul_le_mul_of_nonneg_left (hmax hu) hL)
    have he := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u v => (hder u v).hasDerivWithinAt) aux (left_end s t) hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at he
    have hab : |x-s| ≤ |t-s| := by
      rcases le_total s t with hle|hle
      · rw [slab,min_eq_left hle,max_eq_right hle] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hx.2]
      · rw [slab,min_eq_right hle,max_eq_left hle] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hx.1]
    exact (he.trans (mul_le_mul_of_nonneg_left hab (by positivity))).trans_eq (by ring)
  have hzle : F z ≤ 2*F s := by
    linarith only [mul_le_mul_of_nonneg_right hsmall hn,(abs_le.mp (bound z hz)).2]
  exact ((bound t (right_end s t)).trans (mul_le_mul_of_nonneg_left hzle
    (by positivity))).trans_eq (by ring)

end ModularTime.Gowdy
