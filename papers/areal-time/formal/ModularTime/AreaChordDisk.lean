import ModularTime.AreaChordIntegral

/-! Represent each complex target in the closed unit disk by a probability
on two endpoints. The zero-weight case is the point one. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {x y : ℝ}

theorem circle_angle (hx : x < 1) (h : x^2+y^2=1) :
    ∃ d ∈ arc, cos d = x ∧ sin d = y := by
  have hl : -1 ≤ x := by nlinarith only [h,sq_nonneg y]
  have ha := arccos_pos.mpr hx
  have hb := arccos_le_pi x
  have hc := cos_arccos hl hx.le
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1-x^2=y^2 by linarith only [h],sqrt_sq_eq_abs]
  rcases le_total 0 y with hy|hy
  · exact ⟨arccos x,⟨ha,by linarith only [hb,pi_pos]⟩,hc,hs.trans (abs_of_nonneg hy)⟩
  refine ⟨2*π-arccos x,⟨by linarith only [hb,pi_pos],by linarith only [ha]⟩,?_,?_⟩
  · rw [cos_two_pi_sub,hc]
  rw [sin_two_pi_sub,hs,abs_of_nonpos hy,neg_neg]

def mass (x y : ℝ) := ((1-x)^2+y^2)/(2*(1-x))

theorem disk (h : x^2+y^2 ≤ 1) :
    mass x y ∈ Icc (0:ℝ) 1 ∧
      ∃ d ∈ arc, x=1-mass x y+mass x y*cos d ∧ y=mass x y*sin d := by
  have hx : x ≤ 1 := by nlinarith only [h,sq_nonneg y]
  rcases hx.eq_or_lt with e|hx'
  · have ey : y=0 := by rw [e] at h; nlinarith only [h]
    rw [e,ey,show mass 1 0=0 by simp [mass]]
    exact ⟨⟨le_rfl,zero_le_one⟩,π,⟨pi_pos,by linarith only [pi_pos]⟩,by ring,by ring⟩
  let p := mass x y
  have ht := sub_pos.mpr hx'
  have hp : 0 < p := by unfold p mass; positivity
  have he : 2*p*(1-x)=(1-x)^2+y^2 := by
    unfold p mass
    field_simp
  refine ⟨⟨hp.le,?_⟩,?_⟩
  · unfold mass
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  have hh : (1-(1-x)/p)^2+(y/p)^2=1 := by
    field_simp
    linarith only [he]
  obtain ⟨d,hd,hc,hs⟩ := circle_angle (sub_lt_self 1 (div_pos ht hp)) hh
  refine ⟨d,hd,?_,?_⟩
  · change x=1-p+p*cos d
    rw [hc,mul_sub,mul_div_cancel₀ _ hp.ne']
    ring
  change y=p*sin d
  rw [hs,mul_div_cancel₀ _ hp.ne']

end ModularTime.Gowdy.HistoryReader.DiskChord
