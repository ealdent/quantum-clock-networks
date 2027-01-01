import ModularTime.AreaShiftIntegral

/-! The gain in the correction is strict for any positive transfer of the
budget. No asymptotic Toeplitz claim is used to prove this property. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open MeasureTheory Read

theorem support_strict {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ u ∈ Ioo (0:ℝ) 1, ∃ d > 0, Above f u d) :
    StrictMonoOn f (Icc 0 1) := by
  have hm : MonotoneOn f (Icc 0 1) := by
    apply support_mono hc
    intro u hu
    obtain ⟨d,hd,hh⟩ := hs u hu
    exact ⟨d,hd.le,hh⟩
  intro x hx y hy hxy
  obtain ⟨z,hx',hy'⟩ := exists_between hxy
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hx',hy'.trans_le hy.2⟩
  obtain ⟨d,hd,h⟩ := hs z hz
  by_contra! bad
  have hl : IsMinOn f (Icc x z) z := by
    intro u hu
    have ht : u ∈ Icc x z := hu
    exact ((hm (Ioo_subset_Icc_self hz) hy hy'.le).trans bad).trans
      (hm hx ⟨hx.1.trans ht.1,ht.2.trans hz.2.le⟩ ht.1)
  exact hd.not_ge (above_min h hl hx.1 hx' hz.2)

theorem density_strict {t : ℝ} (ht : |t| ≤ π) (hb : 0 < chord t) :
    StrictAntiOn (fun u => density u t) (Icc 0 1) := by
  have hc : ContinuousOn (fun u => density u t) (Icc 0 1) :=
    (((symbol_cont ht).log fun _ hu => (hb.trans_le (lower ht hu)).ne').sub
      continuousOn_const).div_const _
  have hr : MapsTo (fun u : ℝ => 1-u) (Icc 0 1) (Icc 0 1) :=
    fun u hu => ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hh : StrictMonoOn (fun u => density (1-u) t) (Icc 0 1) := by
    apply support_strict (hc.comp (continuous_const.sub continuous_id).continuousOn hr)
    intro u hu
    obtain ⟨d,hd,_,h⟩ := density_contact ht hb
      (show 1-u ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩)
    exact ⟨-d,neg_pos.mpr hd,h.reflect⟩
  intro x hx y hy hxy
  simpa using hh (hr hy) (hr hx) (sub_lt_sub_left hxy 1)

theorem correction_strict : StrictMonoOn correction (Icc 0 1) := by
  intro x hx y hy hxy
  have hz : ∀ᵐ t ∂circle, t ≠ 0 := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    simp [ae_iff]
  have hp : ∀ᵐ t ∂circle, 0 < (density x - density y) t := by
    filter_upwards [circle_support,hz] with t ht hn
    have ht' := abs_le.mpr (show -π ≤ t ∧ t ≤ π from ⟨ht.1.le,ht.2⟩)
    have h : 0 < chord t := pos_of_mul_pos_right
      ((show 0 < 4*t^2 by positivity).trans_le (chord_lower ht')) (sq_nonneg _)
    exact sub_pos.mpr (density_strict ht' h hx hy hxy)
  have hh : Function.support (density x - density y) =ᵐ[circle] (univ : Set ℝ) := by
    filter_upwards [hp] with t ht
    exact propext ⟨fun _ => mem_univ t,fun _ => ht.ne'⟩
  have hi := (integral_pos_iff_support_of_nonneg_ae
    (hp.mono fun _ h => h.le) ((density_int hx).sub (density_int hy))).mpr (by
      rw [measure_congr hh,measure_univ]; exact one_pos)
  simp only [Pi.sub_apply,integral_sub (density_int hx) (density_int hy)] at hi
  unfold correction
  linarith only [hi]

end ModularTime.Gowdy.HistoryReader.Shift
