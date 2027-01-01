import ConeTriangle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Classical fields and partial derivatives in time and shape -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

def dt (f : Field) (p : ℝ × ℝ) : ℂ := deriv (fun t => f (t,p.2)) p.1

def dx (f : Field) (p : ℝ × ℝ) : ℂ := deriv (fun x => f (p.1,x)) p.2

def Supported (f : Field) : Prop :=
  ∀ T : ℝ, ∃ A : ℝ, ∀ t x : ℝ, |t| ≤ T → A < |x| → f (t,x) = 0

structure Solves (v : ℝ) (U : ℝ × ℝ → ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  eqn : ∀ p, dt (dt f) p = (v:ℂ)^2 * dx (dx f) p - (U p:ℂ) * f p
  support : Supported f

variable {f : Field}

private theorem time_line (hf : Differentiable ℝ f) (t x : ℝ) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t :=
  (hf (t,x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))

private theorem space_line (hf : Differentiable ℝ f) (t x : ℝ) :
    HasDerivAt (fun y => f (t,y)) (fderiv ℝ f (t,x) (0,1)) x :=
  (hf (t,x)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' x))

theorem dt_eq (hf : Differentiable ℝ f) :
    dt f = fun p => fderiv ℝ f p (1,0) :=
  funext fun p => (time_line hf p.1 p.2).deriv

theorem dx_eq (hf : Differentiable ℝ f) :
    dx f = fun p => fderiv ℝ f p (0,1) :=
  funext fun p => (space_line hf p.1 p.2).deriv

theorem dt_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dt f) := by
  rw [dt_eq (hf.differentiable (by norm_num))]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem dx_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dx f) := by
  rw [dx_eq (hf.differentiable (by norm_num))]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem dtt_cont (hf : ContDiff ℝ 2 f) : Continuous (dt (dt f)) := by
  have h := dt_smooth hf
  rw [dt_eq (h.differentiable le_rfl)]
  exact ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem dxx_cont (hf : ContDiff ℝ 2 f) : Continuous (dx (dx f)) := by
  have h := dx_smooth hf
  rw [dx_eq (h.differentiable le_rfl)]
  exact ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem has_dt (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    HasDerivAt (fun s => f (s,x)) (dt f (t,x)) t :=
  (time_line (hf.differentiable (by norm_num)) t x).differentiableAt.hasDerivAt

theorem has_dx (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    HasDerivAt (fun y => f (t,y)) (dx f (t,x)) x :=
  (space_line (hf.differentiable (by norm_num)) t x).differentiableAt.hasDerivAt

theorem has_dtt (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    HasDerivAt (fun s => dt f (s,x)) (dt (dt f) (t,x)) t :=
  (time_line ((dt_smooth hf).differentiable le_rfl) t x).differentiableAt.hasDerivAt

theorem has_dxx (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    HasDerivAt (fun y => dx f (t,y)) (dx (dx f) (t,x)) x :=
  (space_line ((dx_smooth hf).differentiable le_rfl) t x).differentiableAt.hasDerivAt

theorem Supported.compact (hf : Supported f) (t : ℝ) :
    HasCompactSupport (fun x => f (t,x)) := by
  obtain ⟨A,h⟩ := hf |t|
  exact HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A)) fun x hx =>
    h t x le_rfl (lt_of_not_ge fun k => hx (abs_le.mp k))

#print axioms dt_eq
#print axioms dx_eq
#print axioms has_dt
#print axioms has_dx
#print axioms has_dtt
#print axioms has_dxx
#print axioms dtt_cont
#print axioms dxx_cont
#print axioms Supported.compact
end ADM.Cone.KG
