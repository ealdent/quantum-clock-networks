import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Uncorrected Euler dilation kills every nonconstant variance state

The argument only uses sesquilinearity and symmetry. Positivity, a
measure representation, and continuity are unnecessary.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

def euler : Module.End ℂ ℂ[X] := (LinearMap.mul ℂ ℂ[X] X).comp derivative

theorem euler_apply (p : ℂ[X]) : euler p = X * derivative p := rfl

def corrected : Module.End ℂ ℂ[X] :=
  euler + (1/2:ℂ) • (LinearMap.mul ℂ ℂ[X] (1-X))

theorem corrected_apply (p : ℂ[X]) :
    corrected p = euler p + (1/2:ℂ) • ((1-X)*p) := rfl

theorem euler_pow (n : ℕ) : euler (X^n) = (n:ℂ) • (X^n : ℂ[X]) := by
  cases n with
  | zero => simp [euler_apply]
  | succ n =>
    rw [euler_apply,derivative_X_pow_succ,← C_mul',mul_left_comm,← pow_succ',Nat.cast_add,Nat.cast_one]

abbrev Form := ℂ[X] →ₛₗ[starRingEnd ℂ] ℂ[X] →ₗ[ℂ] ℂ

variable (F : Form)
variable (h : ∀ p q, F ((-Complex.I) • euler p) q = F p ((-Complex.I) • euler q))

include h in
theorem powers_orthogonal (m n : ℕ) (hmn : m+n ≠ 0) : F (X^m) (X^n) = 0 := by
  have e := h (X^m) (X^n)
  simp only [euler_pow,map_smulₛₗ,RingHom.id_apply,LinearMap.smul_apply,smul_eq_mul,
    map_neg,map_natCast,Complex.conj_I,neg_neg] at e
  apply mul_left_cancel₀ (show Complex.I * ((m:ℂ) + n) ≠ 0 from
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hmn))
  rw [mul_zero]
  linear_combination e

include h in
theorem uncorrected (p q : ℂ[X]) :
    F p q = conj (p.eval 0) * q.eval 0 * F 1 1 := by
  have base (m n : ℕ) :
      F (X^m) (X^n) = conj ((X^m : ℂ[X]).eval 0) * (X^n : ℂ[X]).eval 0 * F 1 1 := by
    cases m <;> cases n
    · simp
    all_goals
      rw [powers_orthogonal F h _ _ (by omega)]
      simp
  have row (m : ℕ) (r : ℂ[X]) :
      F (X^m) r = conj ((X^m : ℂ[X]).eval 0) * r.eval 0 * F 1 1 := by
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,hp,hq,eval_add]; ring
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,C_mul',map_smul,eval_smul,smul_eq_mul,smul_eq_mul,base]
      ring
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add,LinearMap.add_apply,hp,hr,eval_add,map_add]
    ring
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial,C_mul',map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
      eval_smul,smul_eq_mul,map_mul,row]
    ring

theorem uncorrected_scaled (c : ℝ) (hc : c ≠ 0)
    (hcF : ∀ p q, F (((c:ℂ)*(-Complex.I)) • euler p) q =
      F p (((c:ℂ)*(-Complex.I)) • euler q)) (p q : ℂ[X]) :
    F p q = conj (p.eval 0) * q.eval 0 * F 1 1 := by
  refine uncorrected F ?_ p q
  intro a b
  have h' := hcF a b
  rw [mul_smul,mul_smul,map_smulₛₗ,LinearMap.smul_apply,Complex.conj_ofReal,map_smul (F a),
    smul_eq_mul,smul_eq_mul] at h'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc) h'

#print axioms uncorrected
#print axioms uncorrected_scaled
end ADM.Quantum.HalfFock.Dilation
