import GowdyWeylAction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Normalized Gaussian Weyl coefficients on the real line -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


def prefactor (u : ℝ) := (Real.sqrt (Real.sqrt (Real.pi/u)))⁻¹

theorem prefactor_pos {u : ℝ} (hu : 0 < u) : 0 < prefactor u := by
  unfold prefactor
  positivity

theorem prefactor_sq {u : ℝ} (hu : 0 < u) :
    prefactor u ^ 2 * Real.sqrt (Real.pi / u) = 1 := by
  rw [prefactor,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),inv_mul_cancel₀]
  positivity

theorem prefactor_fourth {u : ℝ} (hu : 0 < u) : prefactor u ^ 4 = u/Real.pi := by
  have h : 0 < Real.pi/u := by positivity
  rw [show 4 = 2*2 by rfl,prefactor,pow_mul,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt h.le,inv_div]

def shape (u s x : ℝ) : ℂ := (prefactor u : ℂ) *
  Complex.exp (((-u*x^2/2:ℝ):ℂ) + ((s*x^2/2:ℝ):ℂ)*Complex.I)

theorem shape_norm_sq (u s x : ℝ) :
    ‖shape u s x‖^2 = prefactor u ^ 2 * Real.exp (-u*x^2) := by
  simp only [shape,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
  rw [sq (Real.exp _),← Real.exp_add,add_halves]

private theorem shape_mem {u : ℝ} (hu : 0 < u) (s : ℝ) : MemLp (shape u s) 2 volume := by
  have hc : Continuous (shape u s) := by unfold shape; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [shape_norm_sq]
  exact (integrable_exp_neg_mul_sq hu).const_mul _

def gaussian (u s : ℝ) (hu : 0 < u) : H := (shape_mem hu s).toLp _

theorem gaussian_ae (u s : ℝ) (hu : 0 < u) :
    ⇑(gaussian u s hu) =ᵐ[volume] shape u s := (shape_mem hu s).coeFn_toLp

theorem gaussian_ne (u s : ℝ) (hu : 0 < u) : ∀ᵐ x ∂volume, gaussian u s hu x ≠ 0 := by
  filter_upwards [gaussian_ae u s hu] with x hx
  rw [hx,shape]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (prefactor_pos hu).ne') (Complex.exp_ne_zero _)

def vacuum : H := gaussian 1 0 zero_lt_one

theorem vacuum_ae : ⇑vacuum =ᵐ[volume] fun x : ℝ =>
    ((Real.pi ^ (-(1:ℝ)/4) : ℝ) : ℂ) * Complex.exp (((-x^2/2:ℝ) : ℂ)) := by
  have hn : prefactor 1 = Real.pi ^ (-(1:ℝ)/4) := by
    rw [prefactor,div_one,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le,← Real.rpow_neg Real.pi_pos.le]
    congr 1
    ring
  filter_upwards [gaussian_ae 1 0 zero_lt_one] with x hx
  simpa [vacuum,shape,hn] using hx

theorem vacuum_ne : ∀ᵐ x ∂volume, vacuum x ≠ 0 := gaussian_ne _ _ _

private def kernel (u t : ℝ) (x : ℝ) :=
  Complex.exp (Complex.I * t * x) * Complex.exp (-(u:ℂ) * (x:ℂ)^2)

private theorem regroup (a x y z t r s : ℂ) (h : x+y+z = t+(r+s)) :
    (a * Complex.exp x) * (Complex.exp y * (a * Complex.exp z)) =
    a^2 * Complex.exp t * (Complex.exp r * Complex.exp s) := by
  calc
    _ = a^2 * Complex.exp (x+y+z) := by rw [Complex.exp_add,Complex.exp_add]; ring
    _ = _ := by rw [h,Complex.exp_add,Complex.exp_add]; ring

private theorem center (u s q p x : ℝ) :
    (starRingEnd ℂ) (shape u s x) * (phase (p*(x-q/2)) * shape u s (x-q)) =
    (prefactor u:ℂ)^2 * Complex.exp (-(u:ℂ)*q^2/4) * kernel u (p-s*q) (x-q/2) := by
  simp only [phase,shape,kernel,map_mul,← Complex.exp_conj, map_add,Complex.conj_ofReal,
    Complex.conj_I]
  apply regroup
  push_cast
  ring

private theorem integral_kernel (u t : ℝ) (hu : 0 < u) :
    (∫ x, kernel u t x) = (Real.sqrt (Real.pi/u):ℂ) * Complex.exp (-(t:ℂ)^2/(4*u)) := by
  have h : 0 < (u:ℂ).re := hu
  unfold kernel
  rw [fourierIntegral_gaussian h,← integral_gaussian_complex h,← integral_gaussian u,
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]

theorem gaussian_coefficient (u s : ℝ) (hu : 0 < u) (q p : ℝ) :
    ⟪gaussian u s hu,W q p (gaussian u s hu)⟫_ℂ =
    (Real.exp (-(u*q^2+(p-s*q)^2/u)/4):ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x : ℝ, (prefactor u:ℂ)^2 * Complex.exp (-(u:ℂ)*q^2/4) *
        kernel u (p-s*q) (x-q/2) := by
      apply integral_congr_ae
      filter_upwards [W_ae q p (gaussian u s hu),gaussian_ae u s hu,
        shift_ae q (gaussian_ae u s hu)] with x hx ha hb
      simp only [hx,ha,action,hb,RCLike.inner_apply']
      exact center _ _ _ _ _
    _ = _ := by
      rw [integral_const_mul,integral_sub_right_eq_self (kernel u (p-s*q)),integral_kernel _ _ hu,
        mul_mul_mul_comm,← Complex.ofReal_pow,← Complex.ofReal_mul,prefactor_sq hu,
        Complex.ofReal_one,one_mul,← Complex.exp_add,Complex.ofReal_exp]
      congr 1
      push_cast
      ring

theorem gaussian_norm (u s : ℝ) (hu : 0 < u) : ‖gaussian u s hu‖ = 1 := by
  have he := gaussian_coefficient u s hu 0 0
  rw [W_zero,inner_self_eq_norm_sq_to_K] at he
  simp only [mul_zero,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,
    neg_zero,Real.exp_zero,Complex.ofReal_one] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  change (‖gaussian u s hu‖:ℂ) ^ 2 = 1 at he
  exact_mod_cast he

theorem vacuum_norm : ‖vacuum‖ = 1 := gaussian_norm _ _ _

theorem vacuum_coefficient (q p : ℝ) :
    ⟪vacuum,W q p vacuum⟫_ℂ = (Real.exp (-(q^2+p^2)/4):ℂ) := by
  simpa [vacuum] using gaussian_coefficient 1 0 zero_lt_one q p

#print axioms gaussian_coefficient
#print axioms vacuum_ae
#print axioms vacuum_norm
#print axioms vacuum_coefficient
end ADM.Gowdy.Weyl
