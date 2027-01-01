import ModularTime.AreaHistoryWindow
import Mathlib.NumberTheory.ZetaValues

/-! Exact Fourier constant for the linear small-separation law. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset Set
set_option maxHeartbeats 1000000

theorem bernoulli_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
      x^2-x+1/6 := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add,Polynomial.map_add,Polynomial.map_monomial,Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [bernoulli_one,bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  norm_num
  ring

theorem cos_sum {x : ℝ} (hx : x ∈ Icc (0:ℝ) π) :
    HasSum (fun n : ℕ => 1/(n:ℝ)^2 * cos (2*(n*x))) (x^2-π*x+π^2/6) := by
  have h : x/π ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 pi_pos.le,(div_le_one pi_pos).mpr hx.2⟩
  have hh := hasSum_one_div_nat_pow_mul_cos one_ne_zero h
  rw [mul_one,bernoulli_eval] at hh
  convert hh using 1
  · ext n
    rw [show 2*π*n*(x/π) = 2*(n*x) by field_simp]
  · norm_num [Nat.factorial]
    field_simp

theorem sin_cost {x : ℝ} (hx : x ∈ Icc (0:ℝ) π) :
    HasSum (fun n : ℕ => sin (n*x)^2/(n:ℝ)^2) (x*(π-x)/2) := by
  convert (hasSum_zeta_two.sub (cos_sum hx)).div_const 2 using 1
  · ext n
    have he : cos (2*(n*x)) = 1-2*sin (n*x)^2 := by
      rw [cos_two_mul]
      linarith only [sin_sq_add_cos_sq (n*x)]
    rw [he]
    ring
  · ring

end ModularTime.Gowdy.History
