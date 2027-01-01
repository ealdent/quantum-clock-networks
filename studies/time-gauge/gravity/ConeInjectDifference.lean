import ConeInjectUniform

/-! # The homogeneous bilinear estimate controls charge differences -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

private theorem smooth_sub (h : ℝ) (hf : Continuous f) (hg : Continuous g) (p : ℝ × ℝ) :
    S h (f-g) p = S h f p - S h g p := by
  have c (F : Field) (hc : Continuous F) :
      Continuous (fun r : ℝ => (W r:ℂ) * F (p.1,p.2+h*r)) :=
    (Complex.continuous_ofReal.comp W_cont).mul
      (hc.comp (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
  unfold S avg
  simp only [Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub ((c f hf).intervalIntegrable _ _)
    ((c g hg).intervalIntegrable _ _)

private theorem time_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dt (f-g) = dt f - dt g :=
  funext fun p => ((has_dt hf p.1 p.2).sub (has_dt hg p.1 p.2)).deriv

private theorem Q_sub (h s : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Q h f f s - Q h g g s = Q h (f-g) f s + Q h g (f-g) s := by
  have c (a b : Field) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
      IntervalIntegrable (fun x => row h (S h a) (S h b) (S h (dt a)) (S h (dt b)) (s,x))
        volume (-h⁻¹) h⁻¹ :=
    ((row_cont h (S_cont h ha.continuous) (S_cont h hb.continuous)
      (S_cont h (dt_smooth ha).continuous) (S_cont h (dt_smooth hb).continuous)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  unfold Q total
  rw [← intervalIntegral.integral_sub (c f f hf hf) (c g g hg hg),
    ← intervalIntegral.integral_add (c (f-g) f (hf.sub hg) hf) (c g (f-g) hg (hf.sub hg))]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [row, wedge, time_sub hf hg, smooth_sub h hf.continuous hg.continuous,
    smooth_sub h (dt_smooth hf).continuous (dt_smooth hg).continuous, star_sub]
  ring

theorem Q_difference (hv : v ≠ 0) (hu : Regular U) (hc : Controlled U) (κ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g : State v U κ,
      ‖Q h f.1 f.1 s - Q h g.1 g.1 s‖ ≤
        C * ‖position 0 f - position 0 g‖ * (‖position 0 f‖ + ‖position 0 g‖) := by
  obtain ⟨C,hC,he⟩ := Q_uniform hv hu hc κ s
  refine ⟨C,hC,fun h hh f g => ?_⟩
  rw [Q_sub h s f.2.1.smooth g.2.1.smooth, ← map_sub]
  apply (norm_add_le _ _).trans
  exact (add_le_add (he h hh (f-g) f) (he h hh g (f-g))).trans_eq (by ring)

#print axioms Q_difference
end ADM.Cone.KG.Observe.Smooth
