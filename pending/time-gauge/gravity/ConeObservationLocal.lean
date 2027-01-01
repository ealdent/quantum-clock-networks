import ConeEnergyMoving

/-! # A two-sided energy inequality for the Klein–Gordon solution

The positive mass shift of one absorbs the possibly negative potential.
Only the first time derivative of the potential enters the balance.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

structure Regular (U : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 U
  lower : ∀ p, 1/2 ≤ U p + 1
  rate : ∀ t x, |deriv (fun u => U (u,x)) t| ≤ 2 * (U (t,x)+1)

def level (v : ℝ) (U : ℝ × ℝ → ℝ) (g : Field) (p : ℝ × ℝ) :=
  ‖dt g p‖^2 + v^2 * ‖dx g p‖^2 + (U p+1) * ‖g p‖^2

def energy (v : ℝ) (U : ℝ × ℝ → ℝ) (g : Field) (t : ℝ) :=
  ∫ x : ℝ, level v U g (t,x)

def drift (U : ℝ × ℝ → ℝ) (g : Field) (p : ℝ × ℝ) :=
  2 * ⟪dt g p, g p⟫ + deriv (fun u => U (u,p.2)) p.1 * ‖g p‖^2

def boundary (v : ℝ) (g : Field) (p : ℝ × ℝ) :=
  2 * v^2 * ⟪dt g p, dx g p⟫

def divergence (v : ℝ) (g : Field) (p : ℝ × ℝ) :=
  2 * v^2 * (⟪dt g p, dx (dx g) p⟫ + ⟪dt (dx g) p, dx g p⟫)

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {g : Field}

private theorem rate_cont (hu : ContDiff ℝ 1 U) :
    Continuous (fun p : ℝ × ℝ => deriv (fun u => U (u,p.2)) p.1) := by
  have h (p : ℝ × ℝ) : HasDerivAt (fun u => U (u,p.2)) (fderiv ℝ U p (1,0)) p.1 :=
    ((hu.differentiable le_rfl) p).hasFDerivAt.comp_hasDerivAt (f := fun u => (u,p.2))
      p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have e : (fun p : ℝ × ℝ => deriv (fun u => U (u,p.2)) p.1) =
      fun p => fderiv ℝ U p (1,0) := funext fun p => (h p).deriv
  rw [e]
  exact ((hu.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem level_cont (hu : Regular U) (hg : Solves v U g) : Continuous (level v U g) :=
  (((dt_smooth hg.smooth).continuous.norm.pow 2).add
    (continuous_const.mul ((dx_smooth hg.smooth).continuous.norm.pow 2))).add
      ((hu.smooth.continuous.add continuous_const).mul (hg.smooth.continuous.norm.pow 2))

theorem drift_cont (hu : Regular U) (hg : Solves v U g) : Continuous (drift U g) :=
  (continuous_const.mul ((dt_smooth hg.smooth).continuous.inner hg.smooth.continuous)).add
    ((rate_cont hu.smooth).mul (hg.smooth.continuous.norm.pow 2))

theorem divergence_cont (hg : Solves v U g) : Continuous (divergence v g) :=
  continuous_const.mul ((((dt_smooth hg.smooth).continuous).inner (dxx_cont hg.smooth)).add
    ((Energy.dt_dx_cont hg.smooth).inner (dx_smooth hg.smooth).continuous))

theorem level_deriv (hu : Regular U) (hg : Solves v U g) (t x : ℝ) :
    HasDerivAt (fun u => level v U g (u,x))
      (divergence v g (t,x) + drift U g (t,x)) t := by
  have hU : Differentiable ℝ (fun u => U (u,x)) :=
    (hu.smooth.differentiable le_rfl).comp (differentiable_id.prodMk (differentiable_const x))
  have h := ((has_dtt hg.smooth t x).norm_sq.add
    ((Energy.has_dt_dx hg.smooth t x).norm_sq.const_mul (v^2))).add
    (((hU t).hasDerivAt.add_const 1).mul (has_dt hg.smooth t x).norm_sq)
  convert h using 1
  rw [divergence, drift, hg.eqn, ← Complex.ofReal_pow, ← Complex.real_smul, ← Complex.real_smul,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (g (t,x)) (dt g (t,x)), real_inner_comm (dx g (t,x)) (dt (dx g) (t,x))]
  ring

theorem boundary_deriv (hg : Solves v U g) (t x : ℝ) :
    HasDerivAt (fun y => boundary v g (t,y)) (divergence v g (t,x)) x :=
  ((Energy.has_dx_dt hg.smooth t x).inner ℝ (has_dxx hg.smooth t x)).const_mul (2*v^2)

theorem drift_bound (hu : Regular U) (v : ℝ) (g : Field) (t x : ℝ) :
    |drift U g (t,x)| ≤ 3 * level v U g (t,x) := by
  have hp : (1:ℝ)/2 * ‖g (t,x)‖^2 ≤ (U (t,x)+1) * ‖g (t,x)‖^2 :=
    mul_le_mul_of_nonneg_right (hu.lower _) (sq_nonneg _)
  unfold drift level
  dsimp only
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_mul, abs_of_nonneg (sq_nonneg ‖g (t,x)‖)]
  linarith only [hp, abs_real_inner_le_norm (dt g (t,x)) (g (t,x)),
    mul_le_mul_of_nonneg_right (hu.rate t x) (sq_nonneg ‖g (t,x)‖),
    sq_nonneg (2*‖dt g (t,x)‖ - ‖g (t,x)‖), sq_nonneg ‖dt g (t,x)‖,
    mul_nonneg (sq_nonneg v) (sq_nonneg ‖dx g (t,x)‖)]

#print axioms level_cont
#print axioms drift_cont
#print axioms divergence_cont
#print axioms level_deriv
#print axioms boundary_deriv
#print axioms drift_bound
end ADM.Cone.KG.Observe
