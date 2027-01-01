import ConeFields
import ConeStrip
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Leibniz rule and commutation of the mixed derivatives

All integrals have finite endpoints. No condition at spatial infinity
is needed. The mixed derivative identity follows by differentiating
the spatial fundamental theorem of calculus in time.
-/
noncomputable section
namespace ADM.Cone.Energy
open MeasureTheory Set Filter KG
open scoped Interval Topology RealInnerProductSpace
set_option maxHeartbeats 840000

abbrev Scalar := ℝ × ℝ → ℝ

private theorem strip_sub {f : Field} (hf : Continuous f) (t a b : ℝ) :
    strip (f ∘ Prod.swap) (b,t) - strip (f ∘ Prod.swap) (a,t) =
      ∫ x in a..b, f (t,x) := by
  have c : Continuous (fun x => f (t,x)) := hf.comp (continuous_const.prodMk continuous_id)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable t a) (c.intervalIntegrable a b)).symm

theorem moving {f g : Field} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t x, HasDerivAt (fun u => f (u,x)) (g (t,x)) t)
    {a b : ℝ → ℝ} {t da db : ℝ} (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun u => ∫ x in a u..b u, f (u,x))
      ((∫ x in a t..b t, g (t,x)) + db • f (t,b t) - da • f (t,a t)) t := by
  have h := strip_hasFDerivAt (hf.comp continuous_swap) (hg.comp continuous_swap)
    (fun x u => hd u x)
  have e := ((h (b t,t)).comp_hasDerivAt (f := fun u => (b u,u)) t (hb.prodMk (hasDerivAt_id' t))).sub
    ((h (a t,t)).comp_hasDerivAt (f := fun u => (a u,u)) t (ha.prodMk (hasDerivAt_id' t)))
  simp only [Function.comp_def, linearPair_apply, one_smul] at e
  convert e using 1
  · exact funext fun u => (strip_sub hf u (a u) (b u)).symm
  · rw [← strip_sub hg t (a t) (b t)]
    simp only [Function.comp_def, Prod.swap_prod_mk]
    abel

theorem moving_real {f g : Scalar} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t x, HasDerivAt (fun u => f (u,x)) (g (t,x)) t)
    {a b : ℝ → ℝ} {t da db : ℝ} (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun u => ∫ x in a u..b u, f (u,x))
      ((∫ x in a t..b t, g (t,x)) + db * f (t,b t) - da * f (t,a t)) t := by
  have h := moving (f := fun p => (f p:ℂ)) (g := fun p => (g p:ℂ))
    (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg) (fun u x => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hd u x)) ha hb
  have q := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def, intervalIntegral.integral_ofReal, Complex.reCLM_apply,
    Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] using q

theorem dt_dx_cont {w : Field} (hw : ContDiff ℝ 2 w) : Continuous (dt (dx w)) := by
  have h := dx_smooth hw
  rw [dt_eq (h.differentiable le_rfl)]
  exact ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem has_dt_dx {w : Field} (hw : ContDiff ℝ 2 w) (t x : ℝ) :
    HasDerivAt (fun u => dx w (u,x)) (dt (dx w) (t,x)) t := by
  rw [dt_eq ((dx_smooth hw).differentiable le_rfl)]
  exact (((dx_smooth hw).differentiable le_rfl) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem has_dx_dt {w : Field} (hw : ContDiff ℝ 2 w) (t x : ℝ) :
    HasDerivAt (fun y => dt w (t,y)) (dt (dx w) (t,x)) x := by
  have c := (dx_smooth hw).continuous
  have d := dt_dx_cont hw
  have e (u z : ℝ) : (∫ y in (0:ℝ)..z, dx w (u,y)) = w (u,z) - w (u,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => has_dx hw u y)
      ((show Continuous (fun y => dx w (u,y)) from
        c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have he (z : ℝ) : (∫ y in (0:ℝ)..z, dt (dx w) (t,y)) = dt w (t,z) - dt w (t,0) := by
    have ht := moving c d (has_dt_dx hw) (hasDerivAt_const t 0) (hasDerivAt_const t z)
    simp only [zero_smul, add_zero, sub_zero, e] at ht
    exact ht.unique ((has_dt hw t z).sub (has_dt hw t 0))
  have h : Continuous (fun y => dt (dx w) (t,y)) := d.comp (continuous_const.prodMk continuous_id)
  have q := ((h.integral_hasStrictDerivAt 0 x).hasDerivAt).add_const (dt w (t,0))
  simpa only [he, sub_add_cancel] using q

#print axioms moving
#print axioms moving_real
#print axioms dt_dx_cont
#print axioms has_dt_dx
#print axioms has_dx_dt
end ADM.Cone.Energy
