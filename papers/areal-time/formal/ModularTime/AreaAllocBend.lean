import ModularTime.AreaShiftArc

/-! A global quadratic minorant of each translate of cosine, and the strict
upper tangent on the physical speed interval. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {x y : ℝ}

theorem defect_mono : Monotone (fun x : ℝ => x-sin x) := by
  have hd (x : ℝ) := (hasDerivAt_id' x).sub (hasDerivAt_sin x)
  exact monotone_of_hasDerivAt_nonneg hd (fun x => sub_nonneg.mpr (cos_le_one x))

theorem lower_cos (x y : ℝ) : cos x-sin x*y-y^2/2 ≤ cos (x+y) := by
  let f := fun z : ℝ => cos (x+z)+sin x*z+z^2/2
  have hd (z : ℝ) : HasDerivAt f (sin x+z-sin (x+z)) z := by
    convert ((((hasDerivAt_id' z).const_add x).cos).add
      ((hasDerivAt_id' z).const_mul (sin x))).add ((hasDerivAt_pow 2 z).div_const 2) using 1
    norm_num
    ring
  have hl : f 0 ≤ f y := by
    rcases le_total 0 y with h|h
    · have hm : MonotoneOn f (Ici 0) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ =>
            (hd t).hasDerivWithinAt)
        intro t ht
        have hn : 0 ≤ t := interior_subset ht
        have hh := defect_mono (le_add_of_nonneg_right hn : x ≤ x+t)
        dsimp only at hh
        linarith only [hh]
      exact hm left_mem_Ici h h
    have hm : AntitoneOn f (Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ =>
          (hd t).hasDerivWithinAt)
      intro t ht
      have hn : t ≤ 0 := mem_Iic.mp (interior_subset ht)
      have hh := defect_mono (add_le_of_nonpos_right hn : x+t ≤ x)
      dsimp only at hh
      linarith only [hh]
    exact hm h right_mem_Iic h
  simp only [f,add_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hl
  linarith only [hl]

theorem strict_cos (hx : x ∈ Icc (0:ℝ) (π/2)) (hy : y ∈ Icc (0:ℝ) (π/2))
    (h : x ≠ y) : cos y-cos x+sin x*(y-x) < 0 := by
  have sec (a b : ℝ) (hab : a < b) := exists_hasDerivAt_eq_slope cos (fun z => -sin z)
    hab continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
  rcases h.lt_or_gt with he|he
  · obtain ⟨c,hc,h'⟩ := sec x y he
    have hh : sin x < sin c := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [pi_pos,hx.1]) (hc.2.le.trans hy.2) hc.1
    rw [eq_div_iff (sub_pos.mpr he).ne'] at h'
    linarith only [h',mul_pos (sub_pos.mpr hh) (sub_pos.mpr he)]
  obtain ⟨c,hc,h'⟩ := sec y x he
  have hh : sin c < sin x := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith only [pi_pos,hy.1,hc.1]) hx.2 hc.2
  rw [eq_div_iff (sub_pos.mpr he).ne'] at h'
  linarith only [h',mul_pos (sub_pos.mpr hh) (sub_pos.mpr he)]

end ModularTime.Gowdy.HistoryReader.Allocation
