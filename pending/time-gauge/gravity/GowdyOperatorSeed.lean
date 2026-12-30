import GowdyWeylGaussian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Smooth Gaussian packet representatives on the actual real line

All powers of the position coordinate times a displaced vacuum are
square integrable. This gives an invariant domain without an expansion
in a hypothetical oscillator basis.
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl
set_option maxHeartbeats 1080000

def label (q p : ℝ) : ℂ := q + p * Complex.I

def seed (q p x : ℝ) : ℂ :=
  (prefactor 1 : ℂ) * Complex.exp
    (((p*(x-q/2) : ℝ) : ℂ) * Complex.I + ((-(x-q)^2/2 : ℝ) : ℂ))

theorem seed_formula (q p x : ℝ) :
    seed q p x = phase (p*(x-q/2)) * shape 1 0 (x-q) := by
  simp [seed,phase,shape,Complex.exp_add]
  ring

theorem seed_ae (q p : ℝ) : ⇑(W q p vacuum) =ᵐ[volume] seed q p := by
  filter_upwards [W_ae q p vacuum,shift_ae q (gaussian_ae 1 0 zero_lt_one)] with x hx hg
  rw [hx,action,seed_formula]
  exact congrArg (_ * ·) hg

theorem seed_deriv (q p x : ℝ) :
    HasDerivAt (seed q p) ((label q p - x) * seed q p x) x := by
  have h := ((((hasDerivAt_id' x).sub_const (q/2)).const_mul p).ofReal_comp).mul_const Complex.I
  have g := ((((hasDerivAt_id' x).sub_const q).pow 2).neg.div_const 2).ofReal_comp
  convert (h.add g).cexp.const_mul (prefactor 1 : ℂ) using 1
  simp only [label,seed,Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring

private theorem weight_vacuum (n : ℕ) :
    MemLp (fun x : ℝ => (x:ℂ)^n * shape 1 0 x) 2 volume := by
  have hc : Continuous (fun x : ℝ => (x:ℂ)^n * shape 1 0 x) := by unfold shape; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have he := integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
    (s := ((n*2:ℕ):ℝ)) (by have : (0:ℝ) ≤ ((n*2:ℕ):ℝ) := by positivity
                           linarith)
  apply (he.const_mul (prefactor 1 ^ 2)).congr
  filter_upwards with x
  simp only [norm_mul,mul_pow,shape_norm_sq,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Real.rpow_natCast,pow_mul]
  rw [← abs_pow x n,sq_abs]
  ring

private theorem weight_centered (q p : ℝ) (m : ℕ) :
    MemLp (fun x : ℝ => (((x-q:ℝ):ℂ)^m) * seed q p x) 2 volume := by
  have hc : Continuous (fun x : ℝ => (((x-q:ℝ):ℂ)^m) * seed q p x) := by unfold seed; fun_prop
  refine ((weight_vacuum m).comp_measurePreserving
    (measurePreserving_sub_right volume q)).mono hc.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Function.comp_apply,seed_formula,norm_mul,phase_norm,one_mul,le_refl]

private theorem weight_both (q p : ℝ) (n m : ℕ) :
    MemLp (fun x : ℝ => (x:ℂ)^n * (((x-q:ℝ):ℂ)^m * seed q p x)) 2 volume := by
  induction n generalizing m with
  | zero => simpa using weight_centered q p m
  | succ n ih =>
    apply ((ih (m+1)).add ((ih m).const_mul (q:ℂ))).ae_eq
    filter_upwards with x
    simp only [Pi.add_apply,Complex.ofReal_sub,pow_succ]
    ring

theorem weight_seed (q p : ℝ) (n : ℕ) :
    MemLp (fun x : ℝ => (x:ℂ)^n * seed q p x) 2 volume := by
  simpa only [pow_zero,one_mul] using weight_both q p n 0

#print axioms seed_formula
#print axioms seed_ae
#print axioms seed_deriv
#print axioms weight_seed
end ADM.Gowdy.Operator
