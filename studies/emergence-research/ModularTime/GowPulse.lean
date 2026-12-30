import Mathlib.NumberTheory.ZetaValues
import ModularTime.GowRay

noncomputable section
namespace ModularTime.Gowdy.Metric
open Set Filter Real
open scoped Topology
set_option maxHeartbeats 900000

/-- Exact frequency sum. There is no infrared zero mode in this panel. -/
theorem bernoulli_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
      x^2-x+1/6 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.map_add,
    Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.map_zero, Polynomial.eval_zero, zero_add,
    bernoulli_one,bernoulli_eq_bernoulli'_of_ne_one zero_ne_one,bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),bernoulli'_two]
  norm_num [Nat.choose]
  ring

theorem period_sum {x : ℝ} (h : x ∈ Icc (0:ℝ) π) :
    HasSum (fun n : ℕ => sin (n*x)^2 / n^2) (x*(π-x)/2) := by
  have u : x/π ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 pi_pos.le,
    (div_le_one pi_pos).mpr h.2⟩
  have j := hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero u
  rw [show (2:ℕ)*1=2 by decide,bernoulli_eval] at j
  norm_num [Nat.factorial] at j
  have v := (hasSum_zeta_two.sub j).mul_left (1/2)
  convert v using 1
  · funext n
    rw [sin_sq_eq_half_sub,show 2*π*n*(x/π)=2*(n*x) by field_simp]
    ring
  · field_simp
    ring

theorem folded {x : ℝ} (h : |x| ≤ π) :
    HasSum (fun n : ℕ => sin (((n:ℝ)+1)*x)^2/((n:ℝ)+1)^2) (|x| *(π-|x|)/2) := by
  have f : HasSum (fun n : ℕ => sin (n*x)^2/n^2) (|x| *(π-|x|)/2) := by
    have i := period_sum (show |x| ∈ Icc (0:ℝ) π from ⟨abs_nonneg _,h⟩)
    convert i using 1
    funext n
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,mul_neg,sin_neg,neg_sq]
  have k := (hasSum_nat_add_iff 1 (f:=fun n : ℕ => sin (n*x)^2/n^2)
    (g:=|x| *(π-|x|)/2)).mpr (by simpa using f)
  simpa only [Nat.cast_add,Nat.cast_one] using k

def amplitude (t δ : ℝ) (n : ℕ) :=
  |sin (((n:ℝ)+1)*δ)|/(4*((n:ℝ)+1)*t)

theorem amplitude_power (t : ℝ) {δ : ℝ} (h : |δ| ≤ π) :
    HasSum (fun n => amplitude t δ n ^ 2) (|δ| *(π-|δ|)/(32*t^2)) := by
  convert (folded h).mul_left (1/(16*t^2)) using 1
  · funext n
    rw [amplitude,div_pow,sq_abs,mul_pow,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · ring

theorem inverse_power :
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
  have k := (hasSum_nat_add_iff 1 (f:=fun n : ℕ => 1/(n:ℝ)^2)
    (g:=π^2/6)).mpr (by simpa using hasSum_zeta_two)
  simpa only [Nat.cast_add,Nat.cast_one] using k
end ModularTime.Gowdy.Metric

