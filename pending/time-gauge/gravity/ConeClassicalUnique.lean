import ConeClassical
import ConeChange

/-! # Recovering the characteristic integral equation from a classical solution -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 800000

variable {v : ℝ} {P w : Field} {g h : ℝ → ℂ}

private theorem diagonal_dt (hv : v ≠ 0) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (hw : ContDiff ℝ 2 w) (hdiag : ∀ x, w (x,x) = g x)
    (hvel : ∀ x, (v:ℂ) * (dt w (x,x) - dx w (x,x)) = h x) (x y : ℝ) :
    dt (data v g h) (x,y) = dt w (x,x) := by
  have hderiv : HasDerivAt (fun t : ℝ => w (t,t)) (dt w (x,x) + dx w (x,x)) x := by
    simpa only [Complex.ofReal_one, one_mul] using
      along (hw.differentiable (by norm_num)) ((hasDerivAt_id' x).prodMk (hasDerivAt_id' x))
  rw [show (fun t : ℝ => w (t,t)) = g from funext hdiag] at hderiv
  rw [data_dt v hg hh]
  dsimp only
  rw [hderiv.deriv, ← hvel x]
  have hn : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

private theorem integral_dx_dt (hp : Continuous P) (hw : ContDiff ℝ 2 w)
    (he : ∀ p, dx (dt w) p = P p * w p) (a y : ℝ) :
    (∫ b in y..a, (P*w) (a,b)) = dt w (a,a) - dt w (a,y) := by
  have hd := (dt_smooth hw).differentiable le_rfl
  have hc : Continuous (fun b => (P*w) (a,b)) :=
    (hp.mul hw.continuous).comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => dt w (a,b)) _
    (hc.intervalIntegrable _ _)
  intro b _
  change HasDerivAt _ (P (a,b) * w (a,b)) b
  rw [← he (a,b), dx_eq hd]
  exact (hd (a,b)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))

/-- A classical solution on the plane satisfies the signed integral equation.
For this direction the potential need only be continuous. -/
theorem classical_fixed (hv : v ≠ 0) (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (hw : ContDiff ℝ 2 w)
    (he : ∀ p, dx (dt w) p = P p * w p) (hdiag : ∀ x, w (x,x) = g x)
    (hvel : ∀ x, (v:ℂ) * (dt w (x,x) - dx w (x,x)) = h x)
    (p : ℝ × ℝ) : w p = data v g h p - triangle (P*w) p := by
  obtain ⟨x,y⟩ := p
  have hd := data_c2 v hg hh
  have hderiv (a : ℝ) : HasDerivAt (fun r => data v g h (r,y) - w (r,y))
      (∫ b in y..a, (P*w) (a,b)) a := by
    rw [integral_dx_dt hp hw he, ← diagonal_dt hv hg hh hw hdiag hvel a y]
    exact (has_dt hd a y).sub (has_dt hw a y)
  have hc := inner_cont (hp.mul hw.continuous) y
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hderiv a) (hc.intervalIntegrable y x)
  rw [data_diag, hdiag, sub_self, sub_zero] at eq
  rw [triangle, eq, sub_sub_cancel]

theorem series_unique (hv : v ≠ 0) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (hw : ContDiff ℝ 2 w)
    (he : ∀ p, dx (dt w) p = P p * w p) (hdiag : ∀ x, w (x,x) = g x)
    (hvel : ∀ x, (v:ℂ) * (dt w (x,x) - dx w (x,x)) = h x) :
    w = series P (data v g h) :=
  ADM.Cone.unique hp.continuous (data_c2 v hg hh).continuous hw.continuous
    (classical_fixed hv hp.continuous hg hh hw he hdiag hvel)

/-- Global Cauchy theorem for the characteristic plane.
No compact support, decay, or uniform bound on the potential is required. -/
theorem classical_existsUnique (hv : v ≠ 0) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) :
    ∃! w : Field, ContDiff ℝ 2 w ∧ (∀ p, dx (dt w) p = P p * w p) ∧
      (∀ x, w (x,x) = g x) ∧
      (∀ x, (v:ℂ) * (dt w (x,x) - dx w (x,x)) = h x) := by
  refine ⟨series P (data v g h), ⟨series_c2 v hp hg hh, series_mixed v hp hg hh,
    series_diag v hp hg hh, series_velocity hv hp hg hh⟩, ?_⟩
  rintro w ⟨hw, he, hdiag, hvel⟩
  exact series_unique hv hp hg hh hw he hdiag hvel

#print axioms classical_existsUnique
#print axioms classical_fixed
#print axioms series_unique
end ADM.Cone.KG
