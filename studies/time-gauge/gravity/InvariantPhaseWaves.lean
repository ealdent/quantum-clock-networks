import InvariantPhaseSymbol
import HJProducts

/-! # Spatially integrated scalar phases

These waves are squares of integrated labels. Their configuration-wise
bound is uniform in the phase index. No configuration measure is used.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000
open HJ

def square (a : L) : Wave := mult (metric.v*a) (atom (metric.v*a))

def W (n : ℕ) : Wave := square (Cn n) + square (Sn n)

def trial (n : ℕ) : Wave := ((3*(n:ℝ)^2)⁻¹ : ℝ) • (W (2*n) - W n)

/-- The mixed Hessian with positive sign. The Schrödinger operator
`HJ.gravK` has the opposite sign. -/
def K (N : R) : Module.End ℂ Wave := -gravK N

theorem W_apply (n : ℕ) (z : Q) :
    (W n).val z = (region.calculus.value z (metric.v*Cn n) : ℂ)^2 +
      (region.calculus.value z (metric.v*Sn n) : ℂ)^2 := by
  rw [W,Submodule.coe_add,Pi.add_apply,square,square,mult_apply,mult_apply,
    atom_apply,atom_apply,pow_two,pow_two]

theorem W_norm (n : ℕ) (z : Q) :
    ‖(W n).val z‖ = (region.calculus.value z (metric.v*Cn n))^2 +
      (region.calculus.value z (metric.v*Sn n))^2 := by
  rw [W_apply,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem nonneg_avg (a : R) (h : ∀ x, 0 ≤ eval x a) : 0 ≤ avg a := by
  by_cases ex : ∃ x, 0 < eval x a
  · obtain ⟨x,hx⟩ := ex
    exact (avg_pos_of_point a h x hx).le
  · push_neg at ex
    have he : a = 0 := by
      apply eval_ext
      intro x
      rw [map_zero]
      exact le_antisymm (ex x) (h x)
    rw [he,map_zero]

private theorem euclidean (A B a b t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht2 : t^2 = A^2+B^2) (hu2 : a^2+b^2 = u^2) :
    A*a+B*b ≤ t*u := by
  have he : (t*u)^2 - (A*a+B*b)^2 = (A*b-B*a)^2 := by
    rw [mul_pow,ht2,← hu2]
    ring
  have hl : (A*a+B*b)^2 ≤ (t*u)^2 := by linarith only [he,sq_nonneg (A*b-B*a)]
  exact (le_abs_self _).trans (by simpa only [abs_of_nonneg (mul_nonneg ht hu)] using
    (sq_le_sq.mp hl))

theorem W_bound (n : ℕ) (z : Q) :
    ‖(W n).val z‖ ≤ (region.calculus.value z (metric.v*f))^2 := by
  rw [W_norm]
  let r := region.read z
  let A := avg ((g z).v*r (Cn n))
  let B := avg ((g z).v*r (Sn n))
  let t := Real.sqrt (A^2+B^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = A^2+B^2 := Real.sq_sqrt (by positivity)
  have he : 0 ≤ avg (t • ((g z).v*r f) - A • ((g z).v*r (Cn n)) -
      B • ((g z).v*r (Sn n))) := by
    apply nonneg_avg
    intro x
    have hn := congrArg (eval x) (congrArg r (norm_sq n))
    simp only [map_add,map_pow] at hn
    have h := mul_le_mul_of_nonneg_left
      (euclidean A B _ _ t _ ht (f_pos z x).le ht2 hn) (g_positive z x).le
    simp only [map_sub,map_smul,map_mul,smul_eq_mul]
    dsimp only [r] at *
    linarith only [h]
  simp only [map_sub,map_smul,smul_eq_mul] at he
  change avg (r (metric.v*Cn n))^2 + avg (r (metric.v*Sn n))^2 ≤ avg (r (metric.v*f))^2
  have hr : r metric.v = (g z).v := read_v z
  simp only [map_mul r,hr]
  change A^2 + B^2 ≤ avg ((g z).v*r f)^2
  change 0 ≤ t * avg ((g z).v*r f) - A*A - B*B at he
  nlinarith only [he,ht2,sq_nonneg (t - avg ((g z).v*r f))]

#print axioms W_apply
#print axioms W_norm
#print axioms W_bound
end ADM.Quantum.InvariantPhase
