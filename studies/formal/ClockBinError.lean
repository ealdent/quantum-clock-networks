import Formal.ClockBins

/-!
A finite-width observation recovers the oscillation with a controlled
phase error. The required tolerance is set by angular frequency times
bin radius. It is independent of the ring size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Complex

def orbit (ω u : ℝ) := Complex.exp (↑(u * ω) * I)

omit [NeZero n] [Fact (2 < n)] in
section

theorem chord_le (x : ℝ) : ‖Complex.exp (x*I) - 1‖ ≤ |x| := by
  have u := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at u
  have p : ‖Complex.exp (x*I) - 1‖^2 ≤ |x|^2 := by
    rw [← Complex.normSq_eq_norm_sq,normSq_sub,map_one,map_one,mul_one,exp_ofReal_mul_I_re,
      normSq_eq_norm_sq,norm_exp_ofReal_mul_I,one_pow,sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (x/2),show Real.sin (x/2)^2 ≤ (x/2)^2 from Real.sin_sq_le_sq]
  exact le_of_sq_le_sq p (abs_nonneg _)

theorem lip (ω u v : ℝ) : ‖orbit ω u - orbit ω v‖ ≤ |ω| * |u-v| := by
  have e := chord_le ((u-v)*ω)
  simp only [sub_mul,Complex.ofReal_sub,Complex.exp_sub] at e
  unfold orbit
  rw [div_sub_one (Complex.exp_ne_zero _),norm_div,norm_exp_ofReal_mul_I,div_one,← sub_mul,
    abs_mul,mul_comm |u-v|] at e
  exact e

theorem discretize (ω : ℝ) (d : ℕ) : (step ω n)^d = orbit ω ((d:ℝ)/n) := by
  simp only [step,orbit,← exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring_nf
end

variable {B : Type} [Fintype B] (f : Policy (graph n) B)

theorem bin_accuracy (S : Finset ℕ) (ω u ε : ℝ)
    (h : ∀ d ∈ S, |(d:ℝ)/n - u| ≤ ε) (p : 0 < binMass n S) :
    ‖fringe (pulseState (step ω n) (step_unit ω n) f) (bin S) / (binMass n S:ℂ)
      - orbit ω u‖ ≤ |ω| * ε := by
  have q : (binMass n S:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [bin_fringe,div_sub' q,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_le_iff₀ p,mul_comm (|ω| * ε)]
  simp only [binMass,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d m => ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nn n d),discretize]
  exact mul_le_mul_of_nonneg_left
    ((lip ..).trans (mul_le_mul_of_nonneg_left (h d m) (abs_nonneg ω))) (mass_nn n d)

end ClockNetwork.Hands
