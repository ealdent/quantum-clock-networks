import GowdyRenormRows
import GowdyRenormIntegral

/-!
# Exact cancellation after integration in areal time

The fast cross term in the creation coefficient has an explicit
primitive up to a remainder of order 1/k. Its endpoint value is itself
of order 1/k. The argument keeps the transfer matrix exact.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set MeasureTheory
open UV (Step scaled)
open scoped Interval
set_option maxHeartbeats 930000

variable {k s t a b : ℝ}

theorem quadratic_pair (k t : ℝ) (M : Step) :
    (quadratic k t M).pair =
    ((k/4 : ℝ) : ℂ) * ((R M - ((1/(2*k*t) : ℝ) : ℂ)*X M)^2 + X M ^ 2) := by
  apply Complex.ext <;>
    simp only [Form.pair,quadratic,R,X,sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,div_eq_mul_inv] <;>
    ring

theorem pair_formula (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    let M := scaled k s t
    (raw k s t).pair = (k:ℂ)*M.beta*star M.alpha - X M*R M/(4*t) + X M^2/(16*k*t^2) := by
  intro M
  have h₁ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  change (quadratic k t M).pair = _
  rw [quadratic_pair]
  push_cast
  calc
    _ = (k:ℂ)/4 * (X M^2 + R M^2) - X M*R M/(4*t) + X M^2/(16*k*t^2) := by
      field_simp
      ring
    _ = _ := by rw [X_R]; ring

def endpoint (k s t : ℝ) : ℂ := X (scaled k s t) ^ 2 / (8*k*t)

def slow (k s t : ℝ) : ℂ :=
  let M := scaled k s t
  (k:ℂ) * M.beta * star M.alpha - X M ^ 2 / (16*k*t^2)

theorem X_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => X (scaled k s u)) ((k:ℂ) * R (scaled k s t)) t := by
  have h₁ := (UV.y_deriv_k (UV.launch k s 1 0) hk ht).ofReal_comp
  have h₂ := (UV.y_deriv_k (UV.launch k s 0 1) hk ht).ofReal_comp
  simp only [X,R,scaled,Complex.mk_eq_add_mul_I]
  convert h₁.add (h₂.mul_const Complex.I) using 1
  push_cast
  ring

theorem endpoint_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (endpoint k s) (slow k s t - (raw k s t).pair) t := by
  have h₁ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd := ((hasDerivAt_id' t).ofReal_comp).const_mul (8*(k:ℂ))
  have hd' : 8*(k:ℂ)*t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂
  convert ((X_deriv hk s ht).pow 2).fun_div hd hd' using 1
  rw [pair_formula hk s ht]
  simp only [slow,Pi.pow_apply,Nat.reduceSub,pow_one]
  push_cast
  field_simp
  ring

theorem slow_continuous (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    ContinuousAt (slow k s) t := by
  obtain ⟨h₁,h₂⟩ := UV.scaled_continuous hk s ht
  have h₃ := ((X_deriv hk s ht).continuousAt).pow 2
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact ((continuousAt_const.mul h₂).mul h₁.star).sub
    (h₃.div (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2))
      (mul_ne_zero (mul_ne_zero (by norm_num) hn') (pow_ne_zero _ hn)))

theorem slow_integrable (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (slow k s) volume a b :=
  on_positive (fun _ ht => slow_continuous hk s ht) ha hb

theorem integrated_pair_formula (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (integrated k s a b).pair = (∫ t in a..b, slow k s t) - (endpoint k s b - endpoint k s a) := by
  rw [integrated_pair hk s ha hb]
  have hi := slow_integrable hk s ha hb
  have hj := pair_integrable hk s ha hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => endpoint_deriv hk s ((lt_min ha hb).trans_le hu.1)) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at he
  rw [← he,sub_sub_cancel]

#print axioms quadratic_pair
#print axioms pair_formula
#print axioms X_deriv
#print axioms endpoint_deriv
#print axioms slow_continuous
#print axioms slow_integrable
#print axioms integrated_pair_formula
end ADM.Gowdy.Renorm
