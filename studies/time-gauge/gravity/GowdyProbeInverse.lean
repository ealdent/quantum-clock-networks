import GowdyProbeBounds

/-! # Finite confidence radii for the two unknown positive areas -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Calibration

def ratioRadius (d q D Q : ℝ) := (D*|q| + |d| * Q) / ((|q|/2)*|q|)

def sumRadius (a t D Q : ℝ) :=
  (D*(D+2*|t-a|) + 4 * ratioRadius (t-a) (1/a-1/t) D Q) / (t+a)

def radius (a t B : ℝ) (n : ℕ) :=
  (sumRadius a t (elapsedRadius a t B n) (reciprocalRadius B n) + elapsedRadius a t B n)/2

theorem sqrt_stability {x y : ℝ} (hy : 0 < y) :
    |Real.sqrt x - y| ≤ |x - y^2| / y := by
  rw [le_div_iff₀ hy]
  rcases le_total x 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,zero_sub,abs_neg,abs_of_pos hy,
      abs_of_nonpos (show x-y^2 ≤ 0 by nlinarith)]
    nlinarith
  calc
    _ ≤ |Real.sqrt x - y| * |Real.sqrt x + y| := by
      rw [abs_of_pos (show 0 < Real.sqrt x + y by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = _ := by rw [←abs_mul,mul_comm,←sq_sub_sq,Real.sq_sqrt h]

theorem ratio_stability {d q u v D Q : ℝ} (hq : q ≠ 0) (hd : |u-d| ≤ D)
    (he : |v-q| ≤ Q) (hc : Q ≤ |q|/2) :
    |u/v - d/q| ≤ ratioRadius d q D Q := by
  have hq' := abs_pos.mpr hq
  have hv : |q|/2 ≤ |v| := by
    have h := abs_sub_abs_le_abs_sub q v
    rw [abs_sub_comm q v] at h
    linarith
  have hv' : v ≠ 0 := abs_pos.mp ((half_pos hq').trans_le hv)
  have hx : u/v - d/q = ((u-d)*q - d*(v-q))/(v*q) := by field_simp; ring
  rw [hx,abs_div,abs_mul,ratioRadius]
  have hp := (abs_nonneg _).trans hd
  have hp' := (abs_nonneg _).trans he
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (mul_le_mul_of_nonneg_right hv hq'.le)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hq'.le)
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem sq_stability {u d D : ℝ} (hd : |u-d| ≤ D) :
    |u^2 - d^2| ≤ D * (D + 2 * |d|) := by
  have h : |u+d| ≤ D + 2 * |d| := by
    rw [show u+d = (u-d)+2*d by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact add_le_add hd le_rfl
  rw [sq_sub_sq,mul_comm,abs_mul]
  exact mul_le_mul hd h (abs_nonneg _) ((abs_nonneg _).trans hd)

theorem separated {a t : ℝ} (hne : t ≠ a) : 1/a - 1/t ≠ 0 := by
  rw [one_div,one_div,sub_ne_zero,Ne,inv_inj]
  exact Ne.symm hne

theorem sum_stability {a t u v D Q : ℝ} (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a)
    (hd : |u-(t-a)| ≤ D) (he : |v-(1/a-1/t)| ≤ Q) (hc : Q ≤ |1/a-1/t|/2) :
    |Real.sqrt (u^2 + 4*u/v) - (t+a)| ≤ sumRadius a t D Q := by
  have hi : (t+a)^2 = (t-a)^2 + 4*(t-a)/(1/a-1/t) := by
    have h : 1/a-1/t = (t-a)/(a*t) := by field_simp
    rw [h,div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
    ring
  apply (sqrt_stability (add_pos ht ha)).trans
  rw [sumRadius,hi,show u^2 + 4*u/v - ((t-a)^2 + 4*(t-a)/(1/a-1/t)) =
    (u^2 - (t-a)^2) + 4*(u/v - (t-a)/(1/a-1/t)) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  exact add_le_add (sq_stability hd) (mul_le_mul_of_nonneg_left
    (ratio_stability (separated hne) hd he hc) (by norm_num))

theorem inverse_error {a t D Q : ℝ} {n : ℕ} {f : ℕ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a)
    (hd : |Calibration.leading f n - (t-a)| ≤ D)
    (he : |subleading f n - (1/a-1/t)| ≤ Q) (hc : Q ≤ |1/a-1/t|/2) :
    dist (estimate f n) (a,t) ≤ (sumRadius a t D Q + D)/2 := by
  have h := abs_le.mp (sum_stability ha ht hne hd he hc)
  have h' := abs_le.mp hd
  simp only [Prod.dist_eq,Real.dist_eq,estimate,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith

theorem reconstruction_error {a t B : ℝ} {n : ℕ} {f : ℕ → ℝ}
    (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a)
    (hn : 0 < n) (hT : 0 < triple harmonicSum n)
    (h : discrepancy f (model a t) n ≤ B) (hc : reciprocalRadius B n ≤ |1/a-1/t|/2) :
    dist (estimate f n) (a,t) ≤ radius a t B n :=
  inverse_error ha ht hne (elapsed_error hn h) (reciprocal_error hT h) hc

theorem radius_limit (a t B : ℝ) : Tendsto (radius a t B) atTop (𝓝 0) := by
  have d := elapsedRadius_limit a t B
  have q := reciprocalRadius_limit B
  have r := ((d.mul_const |1/a-1/t|).add (q.const_mul |t-a|)).div_const
    ((|1/a-1/t|/2)*|1/a-1/t|)
  have h := ((((d.mul (d.add_const (2*|t-a|))).add (r.const_mul 4)).div_const (t+a)).add d).div_const 2
  simp only [mul_zero,zero_mul,zero_add,zero_div] at h
  exact h

#print axioms inverse_error
#print axioms reconstruction_error
#print axioms radius_limit
end ADM.Gowdy.Operator.Probe
