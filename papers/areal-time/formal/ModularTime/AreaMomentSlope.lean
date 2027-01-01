import ModularTime.AreaMomentPowers

/-! The supporting slope for the two endpoint moment problem. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 1950000
variable {a z : ℝ}

def plus (a z : ℝ) := (1-z)^a+z^a
def gap (a z : ℝ) := (1-z)^a-z^a
def slope (a z : ℝ) := gap a z/(plus a z*gap (1+a) z)

theorem sides (hz : z ∈ Ioo (0:ℝ) (1/2)) : 0 < 1-z ∧ z < 1-z :=
  ⟨by linarith only [hz.2],by linarith only [hz.2]⟩

theorem plus_pos (a : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) : 0 < plus a z :=
  add_pos (rpow_pos_of_pos (sides hz).1 _) (rpow_pos_of_pos hz.1 _)

theorem gap_pos (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) (1/2)) : 0 < gap a z :=
  sub_pos.mpr (rpow_lt_rpow hz.1.le (sides hz).2 ha)

theorem slope_pos (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) (1/2)) : 0 < slope a z :=
  div_pos (gap_pos ha hz)
    (mul_pos (plus_pos _ hz) (gap_pos (add_pos one_pos ha) hz))

theorem plus_diff (a : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (plus a) (-a*(1-z)^a/(1-z)+a*z^a/z) z := by
  have h1 := hz.1
  have h2 := (sides hz).1
  convert (((hasDerivAt_id' z).const_sub 1).rpow_const (p:=a) (.inl h2.ne')).fun_add
    ((hasDerivAt_id' z).rpow_const (.inl h1.ne')) using 1
  rw [rpow_sub_one h1.ne',rpow_sub_one h2.ne']
  ring

theorem gap_diff (a : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (gap a) (-a*(1-z)^a/(1-z)-a*z^a/z) z := by
  have h1 := hz.1
  have h2 := (sides hz).1
  convert (((hasDerivAt_id' z).const_sub 1).rpow_const (p:=a) (.inl h2.ne')).fun_sub
    ((hasDerivAt_id' z).rpow_const (.inl h1.ne')) using 1
  rw [rpow_sub_one h1.ne',rpow_sub_one h2.ne']
  ring

theorem gap_next (a : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (gap (1+a)) (-(1+a)*plus a z) z := by
  have h1 := hz.1
  have h2 := (sides hz).1
  convert gap_diff (1+a) hz using 1
  rw [rpow_add h2,rpow_add h1,rpow_one,rpow_one,plus]
  field_simp
  ring

theorem plus_next (a : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (plus (1+a)) (-(1+a)*gap a z) z := by
  have h1 := hz.1
  have h2 := (sides hz).1
  convert plus_diff (1+a) hz using 1
  rw [rpow_add h2,rpow_add h1,rpow_one,rpow_one,gap]
  field_simp
  ring

theorem slope_down (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    ∃ d ≤ (0:ℝ), HasDerivAt (slope a) d z := by
  have h1 := hz.1
  have h2 := (sides hz).1
  have h3 := mul_pos (plus_pos a hz) (gap_pos (add_pos one_pos ha.1) hz)
  refine ⟨_,?_,(gap_diff a hz).div ((plus_diff a hz).mul (gap_next a hz)) h3.ne'⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h := power_gap h1 (sides hz).2.le ha
  rw [sub_add_cancel, mul_one] at h
  unfold gap plus
  rw [rpow_add h2,rpow_add h1,rpow_one,rpow_one]
  field_simp
  linarith only [h]

theorem slope_mono (ha : a ∈ Ioc (0:ℝ) 1) :
    AntitoneOn (slope a) (Ioo (0:ℝ) (1/2)) := by
  have he (z : ℝ) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
      DifferentiableAt ℝ (slope a) z ∧ deriv (slope a) z ≤ 0 := by
    obtain ⟨d,hd,h⟩ := slope_down ha hz
    exact ⟨h.differentiableAt,h.deriv.le.trans hd⟩
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact continuousOn_of_forall_continuousAt (fun z hz => (he z hz).1.continuousAt)
  · exact fun z hz => (he z (interior_subset hz)).1.differentiableWithinAt
  exact fun z hz => (he z (interior_subset hz)).2

end ModularTime.Gowdy.Moment
