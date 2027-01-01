import ConeFields
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # From the mixed equation in null coordinates to the wave equation -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 800000

variable {f : Field} {v : ℝ}

private theorem iter_partial (hf : ContDiff ℝ 2 f) (p u r : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ f q u) p r = fderiv ℝ (fderiv ℝ f) p r u := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl p).hasFDerivAt
  rw [(h.clm_apply (hasFDerivAt_const u p)).fderiv]
  simp

theorem mixed (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    dt (dx f) p = dx (dt f) p := by
  have h := hf.differentiable (by norm_num)
  rw [dt_eq ((dx_smooth hf).differentiable le_rfl), dx_eq ((dt_smooth hf).differentiable le_rfl),
    dx_eq h, dt_eq h]
  simp only [iter_partial hf]
  exact (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) _ _

theorem along {t a b : ℝ} {γ : ℝ → ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : HasDerivAt γ (a,b) t) :
    HasDerivAt (fun r => f (γ r)) ((a:ℂ) * dt f (γ t) + (b:ℂ) * dx f (γ t)) t := by
  have h := (hf (γ t)).hasFDerivAt.comp_hasDerivAt t hg
  have k : ((a,b) : ℝ × ℝ) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [k, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at h
  rw [dt_eq hf, dx_eq hf]
  exact h

def null (v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + v*p.1, p.2 - v*p.1)

def back (v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((p.1-p.2)/(2*v), (p.1+p.2)/2)

theorem back_null (hv : v ≠ 0) (p : ℝ × ℝ) : back v (null v p) = p := by
  ext <;> simp only [null, back] <;> field_simp <;> ring

theorem null_back (hv : v ≠ 0) (p : ℝ × ℝ) : null v (back v p) = p := by
  ext <;> simp only [null, back] <;> field_simp <;> ring

theorem null_t (hf : Differentiable ℝ f) (v t x : ℝ) :
    HasDerivAt (fun r => f (null v (r,x)))
      ((v:ℂ)*(dt f (null v (t,x)) - dx f (null v (t,x)))) t := by
  have h : HasDerivAt (fun r => null v (r,x)) (v,-v) t := by
    simpa [null] using (((hasDerivAt_id' t).const_mul v).const_add x).prodMk
      (((hasDerivAt_id' t).const_mul v).const_sub x)
  simpa only [Complex.ofReal_neg, neg_mul, mul_add, mul_neg, sub_eq_add_neg] using along hf h

theorem null_x (hf : Differentiable ℝ f) (v t x : ℝ) :
    HasDerivAt (fun r => f (null v (t,r)))
      (dt f (null v (t,x)) + dx f (null v (t,x))) x := by
  have h : HasDerivAt (fun r => null v (t,r)) (1,1) x :=
    ((hasDerivAt_id' x).add_const (v*t)).prodMk ((hasDerivAt_id' x).sub_const (v*t))
  simpa using along hf h

theorem null_dt (hf : Differentiable ℝ f) (v : ℝ) :
    dt (f ∘ null v) = fun p => (v:ℂ)*(dt f (null v p) - dx f (null v p)) :=
  funext fun p => (null_t hf v p.1 p.2).deriv

theorem null_dx (hf : Differentiable ℝ f) (v : ℝ) :
    dx (f ∘ null v) = fun p => dt f (null v p) + dx f (null v p) :=
  funext fun p => (null_x hf v p.1 p.2).deriv

/-- Equality of differential operators before imposing the field equation. -/
theorem wave_null (hf : ContDiff ℝ 2 f) (v : ℝ) (p : ℝ × ℝ) :
    dt (dt (f ∘ null v)) p - (v:ℂ)^2*dx (dx (f ∘ null v)) p =
    -4*(v:ℂ)^2 * dx (dt f) (null v p) := by
  obtain ⟨t,x⟩ := p
  have ht := (dt_smooth hf).differentiable le_rfl
  have hx := (dx_smooth hf).differentiable le_rfl
  have htt := (((null_t ht v t x).sub (null_t hx v t x)).const_mul (v:ℂ)).deriv
  have hxx := ((null_x ht v t x).add (null_x hx v t x)).deriv
  rw [null_dt (hf.differentiable (by norm_num)), null_dx (hf.differentiable (by norm_num))]
  refine Eq.trans (congrArg₂ (· - ·) htt (congrArg ((v:ℂ)^2 * ·) hxx)) ?_
  rw [mixed hf]
  ring

def coefficient (v : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℂ :=
  (U (back v q):ℂ)/(4*(v:ℂ)^2)

theorem coefficient_c1 (v : ℝ) {U : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (coefficient v U) := by
  exact (Complex.ofRealCLM.contDiff.comp (hu.comp (f := back v) (by unfold back; fun_prop))).div_const _

theorem wave_iff (hf : ContDiff ℝ 2 f) (hv : v ≠ 0) (U : ℝ × ℝ → ℝ) :
    (∀ p, dt (dt (f ∘ null v)) p = (v:ℂ)^2 * dx (dx (f ∘ null v)) p -
      (U p:ℂ) * (f ∘ null v) p) ↔ (∀ q, dx (dt f) q = coefficient v U q * f q) := by
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  constructor
  · intro he q
    have h := wave_null hf v (back v q)
    rw [he, Function.comp_apply, null_back hv] at h
    unfold coefficient
    field_simp
    linear_combination h
  · intro he p
    have h := wave_null hf v p
    rw [he, coefficient, back_null hv] at h
    rw [Function.comp_apply]
    field_simp at h
    linear_combination h

#print axioms mixed
#print axioms along
#print axioms null_t
#print axioms null_x
#print axioms wave_null
#print axioms coefficient_c1
#print axioms wave_iff
end ADM.Cone.KG
