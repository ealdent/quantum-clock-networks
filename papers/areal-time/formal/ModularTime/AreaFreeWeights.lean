import ModularTime.AreaFreeCorrection
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! The error observable z sqrt(w) is chosen so its squared value
divided by the derivative weight is exactly z squared. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Finset
set_option maxHeartbeats 1800000
variable {a B z : ℝ}

def meterWeight (B a z : ℝ) := (1+B*z^2)^a/(1+B)^a
def reading (B a z : ℝ) := z*√(meterWeight B a z)

theorem meter_bounds (hb : 0 ≤ B) (ha : a ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < meterWeight B a z ∧ meterWeight B a z ≤ 1 ∧
    z^2 ≤ meterWeight B a z ∧ 1/meterWeight B a z ≤ den ((1+B)^a) (z^2) := by
  have hq : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz.1 hz.2 2
  have h0 := sq_nonneg z
  have hp : 0 < (1+B)^a := by positivity
  have hc : 1 ≤ (1+B)^a := Real.one_le_rpow (by linarith) ha.1
  have hm : 0 < (1+B*z^2)^a := by positivity
  have h := (Real.concaveOn_rpow ha.1 ha.2).2
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) from (zero_le_one : (0:ℝ) ≤ 1)) (show 1+B ∈ Set.Ici (0:ℝ) by exact add_nonneg zero_le_one hb)
    (sub_nonneg.mpr hq) h0 (sub_add_cancel _ _)
  simp only [smul_eq_mul,Real.one_rpow] at h
  rw [show (1-z^2)*1+z^2*(1+B) = 1+B*z^2 by ring] at h
  unfold meterWeight
  refine ⟨div_pos hm hp,(div_le_one hp).mpr
    (rpow_le_rpow (by positivity) (by linarith only [mul_le_of_le_one_right hb hq]) ha.1),?_,?_⟩
  · rw [le_div_iff₀ hp]
    linarith only [h,hq]
  have hd := den_ge hc hq
  rw [one_div,inv_div,div_le_iff₀ hm]
  have hv := mul_le_mul_of_nonneg_left h (zero_le_one.trans hd)
  unfold den at *
  linarith only [hv,mul_nonneg (mul_nonneg (sq_nonneg ((1+B)^a-1)) h0) (sub_nonneg.mpr hq)]

theorem reading_range (hb : 0 ≤ B) (ha : a ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    z^2 ≤ reading B a z ∧ reading B a z ≤ z ∧ reading B a z^2/meterWeight B a z = z^2 := by
  obtain ⟨hp,h1,h2,_⟩ := meter_bounds hb ha hz
  have h3 := sqrt_le_sqrt h2
  rw [sqrt_sq hz.1] at h3
  have h4 := sqrt_le_sqrt h1
  rw [sqrt_one] at h4
  unfold reading
  exact ⟨by rw [sq]; exact mul_le_mul_of_nonneg_left h3 hz.1, mul_le_of_le_one_right hz.1 h4,
    by rw [mul_pow,sq_sqrt hp.le,mul_div_cancel_right₀ _ hp.ne']⟩

theorem speed_limit {ι : Type*} [Fintype ι] {f v z : ι → ℝ}
    (hb : 0 ≤ B) (ha : a ∈ Icc (0:ℝ) 1) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hn : ∑ i, f i^2 = 1) (ht : ∑ i, f i*v i = 0)
    (hm : moment (fun i => reading B a (z i)) f ≤ 1/2) :
    change (fun i => reading B a (z i)) f v ^ 2 ≤
      moment (fun i => z i^2) f *
      atten ((1+B)^a) (moment (fun i => reading B a (z i)) f) *
      moment (fun i => meterWeight B a (z i)) v := by
  have hd (i : ι) := meter_bounds hb ha (hz i)
  have hg (i : ι) := reading_range hb ha (hz i)
  have he := corrected_speed (η:=0) (C:=(1+B)^a) (w:=fun i => meterWeight B a (z i))
    (g:=fun i => reading B a (z i)) (q:=fun i => z i^2)
    (fun i => (hd i).1) (fun i => (hd i).2.1) hn
    (fun i => (sq_nonneg _).trans (hg i).1) (fun i => (hd i).2.2.2)
    (fun i => by simpa only [add_zero,one_mul] using (hg i).2.2.le)
    (Real.one_le_rpow (by linarith) ha.1) le_rfl
    (fun i => ⟨sq_nonneg _,(hg i).1⟩) hm ht
  simpa only [mul_zero,add_zero,one_mul] using he

end ModularTime.Gowdy.Window
