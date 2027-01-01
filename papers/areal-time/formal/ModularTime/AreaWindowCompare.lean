import ModularTime.AreaWindowSlopes

/-! Comparison at every point of a trimmed clock interval. The
limiting case of a mark exactly at the midpoint is included. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1500000
variable {x y a b : ℝ}

def stem (a b z : ℝ) := log (wave a z)-log (wave b z)
def both (a b y : ℝ) := stem a b y + stem a b (1-y)
def sectionProd (a y : ℝ) := wave a y * wave a (1-y)

theorem stem_deriv (hb : b ≤ a) (hy : 0 < y) (ha : a < first y) :
    HasDerivAt (stem a b) (edge a y-edge b y) y :=
  (((solves a).df y).log (wave_pos hy ha).ne').fun_sub
    (((solves b).df y).log (wave_pos hy (hb.trans_lt ha)).ne')

theorem ends (hx : left x) (hy : y ∈ Icc x (1-x)) (ht : a < node x) :
    (0 < y ∧ a < first y) ∧ (0 < 1-y ∧ a < first (1-y)) := by
  have hp := hx.1.trans_le hy.1
  have hq : 0 < 1-y := by linarith only [hx.1,hy.2]
  exact ⟨⟨hp,below_first hp hy.2 ht⟩,⟨hq,below_first hq (sub_le_sub_left hy.1 _) ht⟩⟩

theorem half_order (hx : left x) (ha : 0 < a) (hb : b ≤ a) (ht : a < node x) :
    MonotoneOn (both a b) (Icc x (1/2)) := by
  have hh {z : ℝ} (hz : z ∈ Icc x (1/2)) : z ∈ Icc x (1-x) :=
    ⟨hz.1,by linarith only [hx.2,hz.2]⟩
  apply increasing (convex_Icc _ _)
    (g:=fun z => edge a z-edge b z-(edge a (1-z)-edge b (1-z)))
  · intro z hz
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ends hx (hh hz) ht
    have h := (stem_deriv hb h1 h2).fun_add
      ((stem_deriv hb h3 h4).comp z ((hasDerivAt_id' z).const_sub 1))
    simpa only [mul_neg,mul_one,← sub_eq_add_neg,Function.comp_def,both] using h
  intro z hz
  obtain ⟨⟨h1,_⟩,⟨_,h4⟩⟩ := ends hx (hh hz) ht
  linarith only [slope_order ha hb h4 h1 (by linarith only [hz.2])]

theorem log_order (hx : left x) (ha : 0 < a) (hb : b ≤ a) (ht : a < node x)
    (hy : y ∈ Icc x (1-x)) : both a b x ≤ both a b y := by
  have h := half_order hx ha hb ht (left_mem_Icc.mpr hx.2.le)
  by_cases hc : y ≤ 1/2
  · exact h ⟨hy.1,hc⟩ hy.1
  have j : 1-y ∈ Icc x (1/2) := ⟨by linarith only [hy.2],by linarith only [hc]⟩
  have hj := h j j.1
  unfold both at *
  rw [sub_sub_cancel,add_comm (stem _ _ (1-y))] at hj
  exact hj

theorem section_info (hx : left x) (ht : a < node x) (hy : y ∈ Icc x (1-x)) :
    0 < sectionProd a y ∧ price y a = wave a 1/sectionProd a y ∧
      log (sectionProd a y) = log (wave a y) + log (wave a (1-y)) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ends hx hy ht
  have hp := wave_pos h1 h2
  have hq := wave_pos h3 h4
  refine ⟨mul_pos hp hq,?_,log_mul hp.ne' hq.ne'⟩
  have hs := wave_step a y (1-y)
  rw [add_sub_cancel] at hs
  unfold price edge sectionProd
  rw [hs]
  field_simp
  ring

theorem compare (hx : left x) (ha : 0 < a) (hb : b ≤ a) (ht : a < node x)
    (hy : y ∈ Icc x (1-x)) :
    sectionProd a x/sectionProd b x ≤ sectionProd a y/sectionProd b y := by
  have h (z : ℝ) (hz : z ∈ Icc x (1-x)) :
      0 < sectionProd a z/sectionProd b z ∧
        log (sectionProd a z/sectionProd b z) = both a b z := by
    obtain ⟨h1,_,h2⟩ := section_info hx ht hz
    obtain ⟨h3,_,h4⟩ := section_info hx (hb.trans_lt ht) hz
    refine ⟨div_pos h1 h3,?_⟩
    rw [log_div h1.ne' h3.ne',h2,h4,both,stem,stem]
    ring
  obtain ⟨h1,h2⟩ := h x (left_mem_Icc.mpr (hy.1.trans hy.2))
  obtain ⟨h3,h4⟩ := h y hy
  rw [← Real.log_le_log_iff h1 h3,h2,h4]
  exact log_order hx ha hb ht hy

end ModularTime.Gowdy.Window
