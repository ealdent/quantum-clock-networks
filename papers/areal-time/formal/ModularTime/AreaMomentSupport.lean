import ModularTime.AreaMomentSlope

/-! The value at the two least favorable signals supports the
entire interval of possible responses. Includes the endpoints by
continuity. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 1950000
variable {a z y : ℝ}

def offset (a l y : ℝ) := (1+l^2*gap (1+a) y^2-2*l*plus (1+a) y)/4

def grad (a l y : ℝ) :=
  (1+a)*l/2*(gap a y-l*(plus a y*gap (1+a) y))

theorem offset_cont (ha : 0 < a) (l : ℝ) : Continuous (offset a l) := by
  unfold offset gap plus
  fun_prop (disch := linarith)

theorem offset_diff (a l : ℝ) (hy : y ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (offset a l) (grad a l y) y := by
  have h := ((((gap_next a hy).pow 2).const_mul (l^2)).const_add 1).fun_sub
    ((plus_next a hy).const_mul (2*l))
  convert h.div_const 4 using 1
  unfold grad
  norm_num
  ring

theorem supported (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (1/2)) :
    offset a (slope a z) y ≤ offset a (slope a z) z := by
  let l := slope a z
  have hc := offset_cont ha.1 l
  have hp := div_pos (mul_pos (add_pos one_pos ha.1) (slope_pos ha.1 hz))
    (by norm_num : (0:ℝ) < 2)
  rcases le_total y z with h | h
  · have h0 : interior (Icc 0 z) ⊆ Ioo (0:ℝ) z := by rw [interior_Icc]
    have h1 {w : ℝ} (hw : w ∈ interior (Icc 0 z)) : w ∈ Ioo (0:ℝ) (1/2) :=
      ⟨(h0 hw).1,(h0 hw).2.trans hz.2⟩
    have hm : MonotoneOn (offset a l) (Icc 0 z) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f':=grad a l) hc.continuousOn
      · exact fun w hw => (offset_diff a l (h1 hw)).hasDerivWithinAt
      intro w hw
      have ht := mul_pos (plus_pos a (h1 hw)) (gap_pos (add_pos one_pos ha.1) (h1 hw))
      exact mul_nonneg hp.le (sub_nonneg.mpr ((le_div_iff₀ ht).mp
        (slope_mono ha (h1 hw) hz (h0 hw).2.le)))
    exact hm ⟨hy.1,h⟩ (right_mem_Icc.mpr hz.1.le) h
  have h0 : interior (Icc z (1/2)) ⊆ Ioo z (1/2) := by rw [interior_Icc]
  have h1 {w : ℝ} (hw : w ∈ interior (Icc z (1/2))) : w ∈ Ioo (0:ℝ) (1/2) :=
    ⟨hz.1.trans (h0 hw).1,(h0 hw).2⟩
  have hm : AntitoneOn (offset a l) (Icc z (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f':=grad a l) hc.continuousOn
    · exact fun w hw => (offset_diff a l (h1 hw)).hasDerivWithinAt
    intro w hw
    have ht := mul_pos (plus_pos a (h1 hw)) (gap_pos (add_pos one_pos ha.1) (h1 hw))
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr ((div_le_iff₀ ht).mp
      (slope_mono ha hz (h1 hw) (h0 hw).1.le)))
  exact hm (left_mem_Icc.mpr hz.2.le) ⟨h,hy.2⟩ h

theorem supported_unit (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) 1) :
    offset a (slope a z) y ≤ offset a (slope a z) z := by
  rcases le_total y (1/2) with h | h
  · exact supported ha hz ⟨hy.1,h⟩
  have he : offset a (slope a z) y = offset a (slope a z) (1-y) := by
    rw [offset,offset,plus,plus,gap,gap,sub_sub_cancel]
    ring
  rw [he]
  exact supported ha hz ⟨sub_nonneg.mpr hy.2,by linarith only [h]⟩

theorem offset_nonneg (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ offset a (slope a z) z := by
  have h0 := (add_pos one_pos ha.1).ne'
  apply le_trans _ (supported ha hz (y:=0) ⟨le_rfl,by norm_num⟩)
  simp only [offset,gap,plus,sub_zero,one_rpow,zero_rpow h0,add_zero,one_pow]
  linarith only [sq_nonneg (1-slope a z)]

end ModularTime.Gowdy.Moment
