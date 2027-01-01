import ConeInjectWeight
import ConeSector

/-! # Derivatives and spatial integration by parts for the weighted average -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def avg (w : ℝ → ℝ) (h : ℝ) (f : Field) (p : ℝ × ℝ) :=
  ∫ r in (0:ℝ)..1, (w r : ℂ) * f (p.1,p.2+h*r)

abbrev S := avg W

theorem avg_cont {w : ℝ → ℝ} (hw : Continuous w) (hf : Continuous f) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => avg w p.1 f p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × (ℝ × ℝ)) r => (w r : ℂ) * f (p.2.1,p.2.2+p.1*r))
    _ continuous_const
  exact (Complex.continuous_ofReal.comp (hw.comp continuous_snd)).mul
    (hf.comp (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.add (continuous_fst.fst.mul continuous_snd))))

theorem S_cont (h : ℝ) (hf : Continuous f) : Continuous (S h f) :=
  (avg_cont W_cont hf).comp (continuous_const.prodMk continuous_id)

theorem param {F G : ℝ × ℝ → ℂ} (hf : Continuous F) (hg : Continuous G)
    (d : ∀ t x, HasDerivAt (fun u => F (u,x)) (G (t,x)) t) (t a b : ℝ) :
    HasDerivAt (fun u => ∫ x in a..b, F (u,x)) (∫ x in a..b, G (t,x)) t := by
  simpa only [zero_smul, add_zero, sub_zero] using
    Energy.moving hf hg d (hasDerivAt_const t a) (hasDerivAt_const t b)

theorem S_dt (h : ℝ) (hf : Continuous f) (hg : Continuous g)
    (d : ∀ t x, HasDerivAt (fun u => f (u,x)) (g (t,x)) t) (t x : ℝ) :
    HasDerivAt (fun u => S h f (u,x)) (S h g (t,x)) t := by
  have c (F : Field) (hc : Continuous F) :
      Continuous (fun p : ℝ × ℝ => (W p.2 : ℂ) * F (p.1,x+h*p.2)) :=
    (Complex.continuous_ofReal.comp (W_cont.comp continuous_snd)).mul
      (hc.comp (continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))))
  exact param (c f hf) (c g hg) (fun u r => (d u (x+h*r)).const_mul (W r : ℂ)) t 0 1

theorem S_dx (h : ℝ) (hf : Continuous f) (hg : Continuous g)
    (d : ∀ t x, HasDerivAt (fun y => f (t,y)) (g (t,x)) x) (t x : ℝ) :
    HasDerivAt (fun y => S h f (t,y)) (S h g (t,x)) x := by
  have c (F : Field) (hc : Continuous F) :
      Continuous (fun p : ℝ × ℝ => (W p.2 : ℂ) * F (t,p.1+h*p.2)) :=
    (Complex.continuous_ofReal.comp (W_cont.comp continuous_snd)).mul
      (hc.comp (continuous_const.prodMk (continuous_fst.add (continuous_const.mul continuous_snd))))
  apply param (c f hf) (c g hg) _ x 0 1
  intro y r
  simpa only [Function.comp_def, one_smul] using
    ((d t (y+h*r)).scomp y ((hasDerivAt_id' y).add_const (h*r))).const_mul (W r : ℂ)

private theorem by_parts {w w' : ℝ → ℝ}
    (dw : ∀ r, HasDerivAt w (w' r) r) (cw : Continuous w') (e₀ : w 0 = 0) (e₁ : w 1 = 0)
    (cg : Continuous g) (d : ∀ t x, HasDerivAt (fun y => f (t,y)) (g (t,x)) x)
    (h : ℝ) (p : ℝ × ℝ) : (h : ℂ) * avg w h g p = -avg w' h f p := by
  have h₁ (r : ℝ) : HasDerivAt (fun z => f (p.1,p.2+h*z))
      ((h : ℂ)*g (p.1,p.2+h*r)) r := by
    simpa only [Function.comp_def, mul_one, Complex.real_smul] using
      (d p.1 (p.2+h*r)).scomp r (((hasDerivAt_id' r).const_mul h).const_add p.2)
  have hc : Continuous (fun r => (h : ℂ)*g (p.1,p.2+h*r)) :=
    continuous_const.mul (cg.comp
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 1) (u := fun r => (w r : ℂ)) (u' := fun r => (w' r : ℂ))
    (v := fun r => f (p.1,p.2+h*r)) (v' := fun r => (h : ℂ)*g (p.1,p.2+h*r))
    (fun r _ => (dw r).ofReal_comp) (fun r _ => h₁ r)
    ((Complex.continuous_ofReal.comp cw).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simp only [e₀,e₁,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at e
  unfold avg
  rw [← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ e
  exact intervalIntegral.integral_congr (fun r _ => mul_left_comm _ _ _)

theorem S_gradient (hf : ContDiff ℝ 2 f) (h : ℝ) (p : ℝ × ℝ) :
    (h : ℂ) * S h (dx f) p = -avg W₁ h f p :=
  by_parts W_deriv W₁_cont (by norm_num [W]) (by norm_num [W])
    (dx_smooth hf).continuous (has_dx hf) h p

theorem S_laplacian (hf : ContDiff ℝ 2 f) (h : ℝ) (p : ℝ × ℝ) :
    (h : ℂ)^2 * S h (dx (dx f)) p = avg W₂ h f p := by
  have e := by_parts W_deriv W₁_cont (by norm_num [W]) (by norm_num [W])
    (dxx_cont hf) (has_dxx hf) h p
  have e' := by_parts W₁_deriv W₂_cont (by norm_num [W₁]) (by norm_num [W₁])
    (dx_smooth hf).continuous (has_dx hf) h p
  rw [sq, mul_assoc, e, mul_neg, e', neg_neg]

theorem S_initial (h : ℝ) (hi : Initial κ f) (x : ℝ) :
    S h (dt f) (0,x) = (Complex.I * (κ:ℂ) - 1/2) * S h f (0,x) := by
  unfold S avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [hi, mul_left_comm]

theorem S_zero (f : Field) (p : ℝ × ℝ) : S 0 f p = f p := by
  simp only [S, avg, zero_mul, add_zero, Prod.mk.eta, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, W_integral, Complex.ofReal_one, one_mul]

#print axioms S_dt
#print axioms S_dx
#print axioms S_gradient
#print axioms S_laplacian
#print axioms S_initial
#print axioms S_zero
end ADM.Cone.KG.Observe.Smooth
