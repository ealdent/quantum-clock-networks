import DiffJetDiffeomorphism
import VolumeLawIntegrate

/-! # A smooth increasing lift of a first-circle sine stretch -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open Real TorusSpace
open scoped ContDiff
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

variable {a : ℝ}

def θ (a t : ℝ) := t + a * sin t

theorem θ_smooth (a : ℝ) : ContDiff ℝ ∞ (θ a) :=
  contDiff_id.add (contDiff_const.mul contDiff_sin)

theorem θ_deriv (a t : ℝ) : HasDerivAt (θ a) (1 + a * cos t) t :=
  (hasDerivAt_id' t).add ((hasDerivAt_sin t).const_mul a)

theorem θ_period (a t : ℝ) : θ a (t + 2*π) = θ a t + 2*π := by
  rw [θ,θ,sin_add_two_pi,add_right_comm]

theorem θ_bound (a t : ℝ) :
    ‖fderiv ℝ (θ a) t - ContinuousLinearMap.id ℝ ℝ‖ ≤ |a| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a)
  intro y
  rw [(θ_deriv a t).hasFDerivAt.fderiv]
  change ‖y • (1 + a*cos t) - y‖ ≤ |a| * ‖y‖
  rw [smul_eq_mul,show y * (1 + a*cos t) - y = a * y * cos t by ring]
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one t)

private theorem circle_exists (ha : |a| < 1) :
    ∃ e : ℝ ≃ₜ ℝ, ⇑e = θ a ∧ ContDiff ℝ ∞ e.symm :=
  DiffJet.diffeo_near_id (θ_smooth a) (c:=⟨|a|,abs_nonneg a⟩) ha (θ_bound a)

def inv (ha : |a| < 1) : ℝ → ℝ := (circle_exists ha).choose.symm

theorem inv_smooth (ha : |a| < 1) : ContDiff ℝ ∞ (inv ha) :=
  (circle_exists ha).choose_spec.2

theorem θ_inv (ha : |a| < 1) (t : ℝ) : θ a (inv ha t) = t := by
  rw [←(circle_exists ha).choose_spec.1,inv,Homeomorph.apply_symm_apply]

theorem inv_θ (ha : |a| < 1) (t : ℝ) : inv ha (θ a t) = t := by
  rw [←(circle_exists ha).choose_spec.1,inv,Homeomorph.symm_apply_apply]

theorem inv_period (ha : |a| < 1) (t : ℝ) : inv ha (t + 2*π) = inv ha t + 2*π := by
  apply (show Function.LeftInverse (inv ha) (θ a) from inv_θ ha).injective
  rw [θ_inv,θ_period,θ_inv]

#print axioms θ
#print axioms θ_smooth
#print axioms θ_deriv
#print axioms θ_period
#print axioms θ_bound
#print axioms inv
#print axioms inv_smooth
#print axioms θ_inv
#print axioms inv_θ
#print axioms inv_period

end ADM.Split.Finite.GNS.Stretch
