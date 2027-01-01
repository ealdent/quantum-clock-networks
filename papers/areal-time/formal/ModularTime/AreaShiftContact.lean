import ModularTime.AreaShiftSpeed

/-! A support from above controls the motion of a continuous minimum. The
argument needs only one such support at each interior point. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

def Above (f : ℝ → ℝ) (t d : ℝ) :=
  ∃ g : ℝ → ℝ, HasDerivAt g d t ∧ g t = f t ∧ ∀ x ∈ Ioo (0:ℝ) 1, f x ≤ g x

variable {f : ℝ → ℝ} {t x y d : ℝ}

theorem above_min (h : Above f t d) (hm : IsMinOn f (Icc x t) t)
    (h0 : 0 ≤ x) (hx : x < t) (ht : t < 1) : d ≤ 0 := by
  obtain ⟨g,hg,he,hl⟩ := h
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT hx] with u hu
  rw [slope_def_field]
  apply div_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hu.2.le)
  rw [he]
  exact sub_nonneg.mpr ((show f t ≤ f u from hm (show u ∈ Icc x t from
    ⟨hu.1.le,hu.2.le⟩)).trans (hl u ⟨h0.trans_lt hu.1,hu.2.trans ht⟩))

theorem Above.tilt (h : Above f t d) (c : ℝ) :
    Above (fun u => f u+c*u) t (d+c) := by
  obtain ⟨g,hg,he,hl⟩ := h
  refine ⟨fun u => g u+c*u,?_,by simp only [he],fun u hu => add_le_add_right (hl u hu) _⟩
  simpa using hg.add ((hasDerivAt_id' t).const_mul c)

theorem support_mono (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ u ∈ Ioo (0:ℝ) 1, ∃ d ≥ 0, Above f u d) : MonotoneOn f (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|e
  · rw [e]
  apply ge_of_tendsto ((hc y hy).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsLT e) (Icc_subset_Icc hx.1 hy.2))).tendsto
  filter_upwards [Ioo_mem_nhdsLT e] with z hz
  by_contra! bad
  let c := (f x-f z)/2
  have cp : 0 < c := by unfold c; linarith
  have ct : f z+c*z < f x+c*x := by
    have ht : z-x ≤ 1 := by linarith only [hx.1,hz.2,hy.2]
    have h := mul_le_mul_of_nonneg_left ht cp.le
    change f z+c*z < f x+c*x
    linarith only [h,cp,show 2*c=f x-f z by unfold c; ring]
  have hc' := hc.mono (Icc_subset_Icc hx.1 (hz.2.le.trans hy.2))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.1.le)
    (hc'.add (continuousOn_const.mul continuousOn_id) (g := fun u => c*u))
  have hl : x < t := ht.1.lt_of_ne (by
    rintro rfl
    exact ct.not_ge (hm (right_mem_Icc.mpr hz.1.le)))
  have hu := (ht.2.trans_lt hz.2).trans_le hy.2
  obtain ⟨d,hd,hs'⟩ := hs t ⟨hx.1.trans_lt hl,hu⟩
  exact (add_pos_of_nonneg_of_pos hd cp).not_ge (above_min (hs'.tilt c)
    (hm.on_subset (Icc_subset_Icc le_rfl ht.2)) hx.1 hl hu)

end ModularTime.Gowdy.HistoryReader.Shift
