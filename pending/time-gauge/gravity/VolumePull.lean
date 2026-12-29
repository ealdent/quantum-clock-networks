import ConeUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A quantum volume variable on the open half-line

Use s = log V and Ψ(V,x) = exp(s/2) f(s,x). This conjugation
eliminates the first derivative produced by the flat V ordering.
Values at V ≤ 0 play no role.
-/
noncomputable section
namespace ADM.Cone.Volume
open Set KG
set_option maxHeartbeats 800000

def pull (f : Field) (p : ℝ × ℝ) :=
  (Real.exp (Real.log p.1 / 2):ℂ) * f (Real.log p.1,p.2)

def lift (Ψ : Field) (p : ℝ × ℝ) :=
  (Real.exp (-(p.1 / 2)):ℂ) * Ψ (Real.exp p.1,p.2)

def positive : Set (ℝ × ℝ) := {p | 0 < p.1}

variable {f Ψ : Field} {V : ℝ}

theorem lift_pull (f : Field) : lift (pull f) = f := by
  funext p
  simp only [lift, pull, Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem pull_lift (Ψ : Field) (hV : 0 < V) (x : ℝ) :
    pull (lift Ψ) (V,x) = Ψ (V,x) := by
  simp only [lift, pull, Real.exp_log hV, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem pull_c2 (hf : ContDiff ℝ 2 f) : ContDiffOn ℝ 2 (pull f) positive := by
  have hl : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.log p.1) positive :=
    contDiffOn_fst.log (fun p h => (show 0 < p.1 from h).ne')
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hl.div_const (2:ℝ)).exp).mul
    (hf.comp_contDiffOn (hl.prodMk contDiffOn_snd))

theorem lift_c2 (h : ContDiffOn ℝ 2 Ψ positive) : ContDiff ℝ 2 (lift Ψ) := by
  have h' : ContDiff ℝ 2 (Ψ ∘ fun p : ℝ × ℝ => (Real.exp p.1,p.2)) :=
    h.comp_contDiff (by fun_prop) (fun p => Real.exp_pos _)
  exact (Complex.ofRealCLM.contDiff.comp (f := fun p : ℝ × ℝ => Real.exp (-(p.1 / 2)))
    (by fun_prop)).mul h'

theorem time_line (hf : Differentiable ℝ f) (s x : ℝ) :
    HasDerivAt (fun t => f (t,x)) (dt f (s,x)) s := by
  rw [dt_eq hf]
  exact (hf (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ x))

theorem time_pull (hf : Differentiable ℝ f) (hV : 0 < V) (x : ℝ) :
    HasDerivAt (fun t => pull f (t,x))
      ((Real.exp (Real.log V/2):ℂ)/(V:ℂ) *
        (dt f (Real.log V,x) + f (Real.log V,x)/2)) V := by
  have hl := Real.hasDerivAt_log hV.ne'
  have h := (((hl.div_const (2:ℝ)).exp).ofReal_comp).mul
    ((time_line hf (Real.log V) x).scomp V hl)
  convert h using 1
  simp only [Complex.real_smul, Function.comp_apply]
  push_cast
  ring

def offset (f : Field) (p : ℝ × ℝ) := dt f p + f p/2

theorem dt_pull (hf : Differentiable ℝ f) (hV : 0 < V) (x : ℝ) :
    dt (pull f) (V,x) = pull (offset f) (V,x) / (V:ℂ) := by
  refine (time_pull hf hV x).deriv.trans ?_
  simp only [pull, offset]
  ring

theorem dtt_pull (hf : ContDiff ℝ 2 f) (hV : 0 < V) (x : ℝ) :
    dt (dt (pull f)) (V,x) =
      (Real.exp (Real.log V/2):ℂ)/(V:ℂ)^2 *
        (dt (dt f) (Real.log V,x) - f (Real.log V,x)/4) := by
  have df := hf.differentiable (by norm_num)
  have hφ : Differentiable ℝ (offset f) :=
    ((dt_smooth hf).differentiable le_rfl).add ((hf.div_const (2:ℂ)).differentiable (by norm_num))
  have h := (time_pull hφ hV x).div ((hasDerivAt_id' V).ofReal_comp) (Complex.ofReal_ne_zero.mpr hV.ne')
  have e (s : ℝ) : dt (offset f) (s,x) = dt (dt f) (s,x) + dt f (s,x) / 2 :=
    ((has_dtt hf s x).add ((has_dt hf s x).div_const _)).deriv
  have h' : (fun t => dt (pull f) (t,x)) =ᶠ[nhds V]
      (fun t => pull (offset f) (t,x) / (t:ℂ)) := by
    filter_upwards [lt_mem_nhds hV] with t ht
    exact dt_pull df ht x
  refine (h.congr_of_eventuallyEq h').deriv.trans ?_
  simp only [e, pull, offset, Complex.ofReal_one]
  have hv := Complex.ofReal_ne_zero.mpr hV.ne'
  field_simp
  ring

theorem dx_pull (hf : Differentiable ℝ f) : dx (pull f) = pull (dx f) := by
  funext ⟨t,x⟩
  have h : HasDerivAt (fun r => f (Real.log t,r)) (dx f (Real.log t,x)) x := by
    rw [dx_eq hf]
    exact (hf (Real.log t,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const _ (Real.log t)).prodMk (hasDerivAt_id' x))
  exact (h.const_mul (Real.exp (Real.log t/2):ℂ)).deriv

theorem dxx_pull (hf : ContDiff ℝ 2 f) : dx (dx (pull f)) = pull (dx (dx f)) := by
  rw [dx_pull (hf.differentiable (by norm_num)), dx_pull ((dx_smooth hf).differentiable le_rfl)]

#print axioms lift_pull
#print axioms pull_lift
#print axioms pull_c2
#print axioms lift_c2
#print axioms dt_pull
#print axioms dtt_pull
#print axioms dx_pull
#print axioms dxx_pull
end ADM.Cone.Volume
