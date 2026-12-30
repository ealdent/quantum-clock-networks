import ModularTime.OddWindow
import ModularTime.Spectral

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {x q : I → ℝ} {c d : I → ℂ} {b W s : ℝ}

def null (x q : I → ℝ) := ∑ i, (q i:ℂ) * Complex.exp (x i * Complex.I) = 0

omit [DecidableEq I] in
theorem null_phase (k : null x q) :
    (∑ i, q i * cos (x i) = 0) ∧ (∑ i, q i * sin (x i) = 0) := by
  have r := congrArg Complex.re k
  have v := congrArg Complex.im k
  constructor
  · simpa [Complex.exp_mul_I,Complex.re_sum,← Complex.ofReal_cos,← Complex.ofReal_sin] using r
  simpa [Complex.exp_mul_I,Complex.im_sum,← Complex.ofReal_cos,← Complex.ofReal_sin] using v

omit [DecidableEq I] in
theorem dual (k : odd W) (a : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ W)
    (l : ∀ i, 0 ≤ q i) (n : ∑ i, q i = 1) (u : null x q) :
    ∑ i, q i * (W+π-2*x i)^2 ≤ W^2+π^2 := by
  obtain ⟨g,r⟩ := null_phase u
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (polynomial k (a i) (h i)) (l i))).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul]
  rw [n]
  simp_rw [show ∀ i, q i * (2*W*π*cos (x i)) = 2*W*π*(q i*cos (x i)) from
    fun _ => mul_left_comm _ _ _,
    show ∀ i, q i * (4*(W-π)*sin (x i)) = 4*(W-π)*(q i*sin (x i)) from
    fun _ => mul_left_comm _ _ _,← mul_sum,g,r]
  ring

omit [DecidableEq I] in
theorem test_weight (f : I → ℝ) (n : ∑ i, population c i = 1)
    (h : ∑ i, conj (d i)*c i*(f i:ℂ) = (b:ℂ)) :
    b^2 ≤ ∑ i, population d i * f i ^ 2 := by
  have t := Mixed.cauchy (fun i => conj (d i)*(f i:ℂ)) c
  have e : ∑ i, conj (d i)*(f i:ℂ)*c i = (b:ℂ) := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    ring
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,show Mixed.size c = 1 from n,mul_one] at t
  simpa only [Mixed.size,norm_mul,Complex.norm_conj,mul_pow,Complex.norm_real,
    population,Real.norm_eq_abs,sq_abs] using t

omit [DecidableEq I] in
/-- The finite exact spectral width obstruction in complex coordinates.
The energies and the positive offset are in units of inverse duration. -/
theorem obstruction (k : odd W) (a : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ W)
    (z : 0 < s) (v : 0 < b) (n : ∑ i, population c i = 1)
    (r : ∑ i, population d i = 1) (u : null x (population d))
    (t : ∑ i, conj (d i)*c i = (b:ℂ))
    (g : ∑ i, conj (d i)*c i*(energy x s i:ℂ) = 0) :
    b^2 * (W+π)^2 < W^2+π^2 := by
  have p : 0 < W := by linarith [k.1,pi_pos]
  have e : ∑ i, conj (d i)*c i*((W+π-2*x i:ℝ):ℂ) = ((b*(W+π+2*s):ℝ):ℂ) := by
    calc
      _ = ∑ i, (conj (d i)*c i*((W+π+2*s:ℝ):ℂ) - 2*(conj (d i)*c i*(energy x s i:ℂ))) := by
        apply sum_congr rfl
        intro i _
        unfold energy
        push_cast
        ring
      _ = _ := by rw [sum_sub_distrib,← sum_mul,← mul_sum,t,g];push_cast;ring
  refine lt_of_lt_of_le ?_ ((test_weight _ n e).trans
    (dual k a h (fun i => sq_nonneg _) r u))
  rw [mul_pow]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
    (sq_pos_of_pos v)

end Bandwidth

end ModularTime.Krylov
end
