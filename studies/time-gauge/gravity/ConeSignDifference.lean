import ConeSignRatio

/-! # Difference of the two orientations of a characteristic square -/
noncomputable section
namespace ADM.Cone.KG.Sign
open MeasureTheory Set Filter
open scoped Interval
set_option maxHeartbeats 1100000

def cross (F : Field) : Field := fun p => F p - F p.swap

def changeRate (v : ℝ) (c : ℂ) (P : Field) (g : ℝ → ℂ) (b r : ℝ) : ℂ :=
  -(c / (v:ℂ)) * g r + ∫ x in r..b, cross (P * wave v c P g) (x,r)

variable {g : ℝ → ℂ} {P w : Field} {a b t v : ℝ}

theorem wave_cont (v : ℝ) (c : ℂ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g) :
    Continuous (wave v c P g) :=
  (series_c2 v hp hg (contDiff_const.mul (hg.of_le (by norm_num)))).continuous

theorem cross_cont {F : Field} (hf : Continuous F) : Continuous (cross F) :=
  hf.sub (hf.comp continuous_swap)

theorem rate_cont (v : ℝ) (c : ℂ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g) (b : ℝ) :
    Continuous (changeRate v c P g b) := by
  have hc : Continuous (cross (P * wave v c P g)) :=
    cross_cont (hp.continuous.mul (wave_cont v c hp hg))
  exact (continuous_const.mul hg.continuous).add
    (interval_cont (hc.comp continuous_swap) continuous_id continuous_const)

theorem difference_deriv (hv : 0 < v) (c : ℂ) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (b r : ℝ) :
    HasDerivAt (fun x => wave v c P g (b,x) - wave v c P g (x,b))
      (changeRate v c P g b r) r := by
  have hh : ContDiff ℝ 1 (fun x => c*g x) := contDiff_const.mul (hg.of_le (by norm_num))
  have hw := series_c2 v hp hg hh
  have h := (has_dx hw b r).sub (has_dt hw r b)
  rw [series_dx v hp hg hh, series_dt v hp hg hh, data_dx v hg hh, data_dt v hg hh] at h
  let F := P * wave v c P g
  have hc : Continuous F := hp.continuous.mul hw.continuous
  have e : (∫ x in r..b, cross F (x,r)) =
      (∫ x in r..b, F (x,r)) - (∫ x in r..b, F (r,x)) :=
    intervalIntegral.integral_sub
      ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have f : edgeX F (r,b) = -(∫ x in r..b, F (r,x)) :=
    intervalIntegral.integral_symm r b
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  change HasDerivAt _ (_ - edgeY F (b,r) - (_ - edgeX F (r,b))) _ at h
  rw [f, edgeY] at h
  convert h using 1
  change -(c/(v:ℂ))*g r + (∫ x in r..b, cross F (x,r)) = _
  rw [e]
  dsimp only
  field_simp
  ring

theorem difference_integral (hv : 0 < v) (c : ℂ) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (h : Tip g a t b) :
    (∫ r in a..t, changeRate v c P g b r) =
      wave v c P g (a,b) - wave v c P g (b,a) := by
  have hh : ContDiff ℝ 1 (fun x => c*g x) := contDiff_const.mul (hg.of_le (by norm_num))
  have he (x : ℝ) (hx : x ∈ Icc t b) := h.zero x hx.1
  have hz {x y : ℝ} (hx : x ∈ Icc t b) (hy : y ∈ Icc t b) := series_zero_on v hp.continuous hg hh he
    (fun x hx => by simp only [he x hx, mul_zero]) hx hy
  have eh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => difference_deriv hv c hp hg b r)
    ((rate_cont v c hp hg b).intervalIntegrable a t)
  rw [show wave v c P g (b,t) = 0 from hz (right_mem_Icc.mpr h.tb) (left_mem_Icc.mpr h.tb),
    show wave v c P g (t,b) = 0 from hz (left_mem_Icc.mpr h.tb) (right_mem_Icc.mpr h.tb),
    sub_self, zero_sub, neg_sub] at eh
  exact eh

#print axioms rate_cont
#print axioms difference_deriv
#print axioms difference_integral
end ADM.Cone.KG.Sign
