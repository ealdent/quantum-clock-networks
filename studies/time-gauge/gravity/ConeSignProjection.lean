import ConeSignDifference

/-! # Projected difference between opposite characteristic directions -/
noncomputable section
namespace ADM.Cone.KG.Sign
open MeasureTheory Set Filter
open scoped Interval
set_option maxHeartbeats 1100000

/-- The profile is real and nonnegative. -/
def Positive (g : ℝ → ℂ) : Prop := ∀ x, g x = (‖g x‖ : ℂ)

/-- On ordered characteristics the projected change of the potential
has the same sign as the projected velocity contribution. -/
structure Aligned (L : ℂ →L[ℝ] ℝ) (P : Field) : Prop where
  short : ∀ u, |L u| ≤ ‖u‖
  ordered : ∀ x y : ℝ, y ≤ x → 0 ≤ L (P (x,y) - P (y,x))

variable {g : ℝ → ℂ} {P w : Field} {L : ℂ →L[ℝ] ℝ} {a b t v M E : ℝ}

theorem cross_lower (hL : Aligned L P) (hpos : Positive g)
    (hM : 0 ≤ M) (hpM : Bound a b M P) (hc : Bound a b E (w - direct g))
    {r x : ℝ} (hr : r ∈ Icc a b) (hx : x ∈ Icc r b) :
    -(2*M*E) ≤ L (cross (P*w) (x,r)) := by
  have hx' : x ∈ Icc a b := ⟨hr.1.trans hx.1,hx.2⟩
  let D := w - direct g
  let Z := P (x,r) * D (x,r) - P (r,x) * D (r,x)
  have hz : ‖Z‖ ≤ 2*M*E := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (hpM x hx' r hr) (hc x hx' r hr) (norm_nonneg _) hM)
      (mul_le_mul (hpM r hr x hx') (hc r hr x hx') (norm_nonneg _) hM)).trans_eq (by ring)
  let d := (‖g x‖ + ‖g r‖)/2
  have hd : 0 ≤ d := by unfold d; positivity
  have e : cross (P*w) (x,r) = d • (P (x,r)-P (r,x)) + Z := by
    simp only [cross, Pi.mul_apply, Prod.swap_prod_mk, Z, D, Pi.sub_apply, direct,
      Complex.real_smul, d, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    rw [← hpos x, ← hpos r]
    ring
  rw [e, map_add, map_smul, smul_eq_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg hd (hL.ordered x r hx.1))
    (abs_le.mp ((hL.short Z).trans hz)).1

theorem rate_lower (v : ℝ) (c : ℂ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (hL : Aligned L P) (hpos : Positive g) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hpM : Bound a b M P) (hc : Bound a b E (wave v c P g - direct g))
    {r : ℝ} (hr : r ∈ Icc a b) :
    L (-(c/(v:ℂ))) * ‖g r‖ - 2*M*E*(b-a) ≤ L (changeRate v c P g b r) := by
  let F := cross (P * wave v c P g)
  have hF : Continuous (fun x => F (x,r)) :=
    (cross_cont (F := P * wave v c P g) (hp.continuous.mul (wave_cont v c hp hg))).comp
      (continuous_id.prodMk continuous_const)
  have e : L (-(c/(v:ℂ)) * g r) = L (-(c/(v:ℂ))) * ‖g r‖ := by
    rw [mul_comm, hpos r, ← Complex.real_smul, map_smul, smul_eq_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm]
  rw [changeRate, map_add, e, sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  change _ ≤ L (∫ x in r..b, F (x,r))
  rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hr.2
    (intervalIntegrable_const (c := -(2*M*E)))
    ((L.continuous.comp hF).intervalIntegrable r b) (fun x hx =>
      cross_lower hL hpos hM hpM hc hr hx)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  refine le_trans ?_ hi
  have he := mul_nonneg (show 0 ≤ 2*M*E by positivity) (sub_nonneg.mpr hr.1)
  linarith only [he]

theorem difference_lower (hv : 0 < v) (c : ℂ) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (hL : Aligned L P) (hpos : Positive g)
    (h : Tip g a t b) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hpM : Bound a b M P) (hc : Bound a b E (wave v c P g - direct g)) :
    L (-(c/(v:ℂ))) * weight g a b - 2*M*E*(b-a)*(t-a) ≤
      L (wave v c P g (a,b) - wave v c P g (b,a)) := by
  rw [← difference_integral hv c hp hg h,
    ← L.intervalIntegral_comp_comm ((rate_cont v c hp hg b).intervalIntegrable _ _)]
  have h1 : Continuous (fun x => L (-(c/(v:ℂ))) * ‖g x‖) :=
    continuous_const.mul hg.continuous.norm
  have hi := intervalIntegral.integral_mono_on (μ := volume) h.at_lt.le
    ((h1.sub (continuous_const (y := 2*M*E*(b-a)))).intervalIntegrable a t)
    ((L.continuous.comp (rate_cont v c hp hg b)).intervalIntegrable a t)
    (fun r hr => rate_lower v c hp hg hL hpos hM hE hpM hc ⟨hr.1,hr.2.trans h.tb⟩)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (t-a)] at hi
  rw [← cut_weight hg.continuous h.tb h.zero a]
  exact hi

#print axioms cross_lower
#print axioms rate_lower
#print axioms difference_lower
end ADM.Cone.KG.Sign
