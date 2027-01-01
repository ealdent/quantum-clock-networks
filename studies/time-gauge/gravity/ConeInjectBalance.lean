import ConeInjectCurrent

/-! # The exact balance after the spatial boundary term is removed -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def bulk (h : ℝ) (f g : Field) (p : ℝ × ℝ) :=
  row h (S h f) (S h g) (S h (dt (dt f))) (S h (dt (dt g))) p

def flow (v h : ℝ) (f g : Field) (p : ℝ × ℝ) :=
  (v:ℂ)^2 * row h (S h f) (S h g) (S h (dx f)) (S h (dx g)) p

def divergence (v h : ℝ) (f g : Field) (p : ℝ × ℝ) :=
  (v:ℂ)^2 * ((cut' h p.2:ℂ) * wedge (S h f p) (S h g p) (S h (dx f) p) (S h (dx g) p) +
    row h (S h f) (S h g) (S h (dx (dx f))) (S h (dx (dx g))) p)

theorem flow_deriv (v h : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    HasDerivAt (fun y => flow v h f g (t,y)) (divergence v h f g (t,x)) x :=
  ((cut_deriv h x).ofReal_comp.mul (wedge_space h hf hg t x)).const_mul ((v:ℂ)^2)

theorem div_cont (v h : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (divergence v h f g) := by
  have hc : Continuous (cut' h) := by unfold cut'; fun_prop
  have ha := S_cont h hf.continuous
  have hb := S_cont h hg.continuous
  exact continuous_const.mul (((Complex.continuous_ofReal.comp (hc.comp continuous_snd)).mul
    ((ha.star.mul (S_cont h (dx_smooth hg).continuous)).sub
      ((S_cont h (dx_smooth hf).continuous).star.mul hb))).add
        (row_cont h ha hb (S_cont h (dxx_cont hf)) (S_cont h (dxx_cont hg))))

theorem Q_balance (v : ℝ) (hh : 0 < h) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    HasDerivAt (Q h f g)
      (∫ x in -h⁻¹..h⁻¹, bulk h f g (t,x) - divergence v h f g (t,x)) t := by
  have hc : Continuous (fun x => divergence v h f g (t,x)) :=
    (div_cont v h hf hg).comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (fun x => bulk h f g (t,x)) :=
    (row_cont h (S_cont h hf.continuous) (S_cont h hg.continuous)
      (S_cont h (dtt_cont hf)) (S_cont h (dtt_cont hg))).comp
        (continuous_const.prodMk continuous_id)
  have hd : (∫ x in -h⁻¹..h⁻¹, divergence v h f g (t,x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => flow_deriv v h hf hg t x)
      (hc.intervalIntegrable _ _)]
    simp [flow, row, (cut_ends hh).1, (cut_ends hh).2]
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hd, sub_zero]
  exact Q_deriv h hf hg t

private theorem cancel (d k : ℂ) (v U : ℝ) (z y a b i j m n : ℂ) :
    d*wedge z y a b - (v:ℂ)^2*(k*wedge z y m n + d*wedge z y i j) =
      d*wedge z y (a-(v:ℂ)^2*i+(U:ℂ)*z) (b-(v:ℂ)^2*j+(U:ℂ)*y) -
        (v:ℂ)^2*k*wedge z y m n := by
  simp only [wedge, Complex.star_def, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]
  ring

theorem balance_eq (v : ℝ) (U : ℝ × ℝ → ℝ) (h : ℝ) (f g : Field) (p : ℝ × ℝ) :
    bulk h f g p - divergence v h f g p =
      row h (S h f) (S h g) (defect v U h f) (defect v U h g) p -
      (v:ℂ)^2*(cut' h p.2:ℂ)*wedge (S h f p) (S h g p) (S h (dx f) p) (S h (dx g) p) :=
  cancel _ _ v (U p) _ _ _ _ _ _ _ _

#print axioms Q_balance
#print axioms balance_eq
end ADM.Cone.KG.Observe.Smooth
