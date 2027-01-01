import HalfUnitarySeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiation of the norm-convergent exponential series -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

theorem term_zero (f : R) (z : ℂ) (p : P) : term f z p 0 = embed p := by simp [term,coefficient]

private theorem coefficient_deriv (z : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coefficient (s*z) (n+1)) (z*coefficient (t*z) n) t := by
  unfold coefficient
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const z).fun_pow (n+1)).div_const
    ((n+1).factorial : ℂ) using 1
  rw [Nat.add_sub_cancel,Nat.factorial_succ]
  push_cast
  field_simp

theorem term_deriv (f : R) (z : ℂ) (p : P) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => term f (s*z) p (n+1))
      (z • term f (t*z) (field f*p) n) t := by
  simp only [term,pow_succ,mul_assoc,smul_smul]
  exact (coefficient_deriv z n t).smul_const _

private theorem wave_tail (f : R) (z : ℂ) (p : P) :
    embed p + (∑' n : ℕ, term f z p (n+1)) = wave f z p := by
  rw [← term_zero f z p]
  exact (entire f z p).of_norm.tsum_eq_zero_add.symm

theorem wave_deriv (f : R) (z : ℂ) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave f (s*z) p) (z • wave f (t*z) (field f*p)) t := by
  let r := ‖t‖ + 1
  let G (n : ℕ) (s : ℝ) := term f (s*z) p (n+1)
  let G' (n : ℕ) (s : ℝ) := z • term f (s*z) (field f*p) n
  have hr : 0 < r := by unfold r; positivity
  have ht : t ∈ Metric.ball (0:ℝ) r := by rw [Metric.mem_ball,dist_zero_right]; unfold r; linarith
  have hu := (entire f (r*z) (field f*p)).mul_left ‖z‖
  have h0 : Summable (fun n => G n t) := (summable_nat_add_iff 1).mpr (entire f (t*z) p).of_norm
  have hb (n : ℕ) (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) r) :
      ‖G' n s‖ ≤ ‖z‖ * ‖term f (r*z) (field f*p) n‖ := by
    rw [Metric.mem_ball,dist_zero_right] at hs
    unfold G'
    rw [norm_smul,term_norm,term_norm,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr.le]
    gcongr
  have e := hasDerivAt_tsum_of_isPreconnected (g:=G) (g':=G') hu Metric.isOpen_ball
    (convex_ball (0:ℝ) r).isPreconnected (fun n s _ => term_deriv f z p n s) hb ht h0 ht
  have he := e.const_add (embed p)
  have hs : HasSum (fun n => G' n t) (z • wave f (t*z) (field f*p)) :=
    (wave_sum f (t*z) _).const_smul z
  rw [hs.tsum_eq] at he
  simpa only [G,wave_tail] using he

theorem wave_smul (f : R) (z : ℂ) (p : P) (t : ℝ) :
    wave (t • f) z p = wave f (t*z) p := by
  refine (wave_sum _ _ _).unique ?_
  convert wave_sum f (t*z) p using 1
  funext n
  rw [term,term,field_smul,smul_pow,smul_mul_assoc,map_smul,smul_smul]
  congr 1
  rw [coefficient,coefficient,mul_pow]
  ring

#print axioms wave_deriv
#print axioms wave_smul
end ADM.Quantum.HalfFock
