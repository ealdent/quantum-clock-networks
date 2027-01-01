import GravOrderedVariance

/-! Finite order-preserving substitutions on the actual test space. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open TorusSpace (R avg)
open Polynomial HalfFock HalfFock.Moments HalfFock.Variance
open scoped NNReal
open Filter Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

open Stationary (Critical)
open Weight (OrderPositive)
abbrev K := ℝ≥0 × ℝ

def value (p : Bivariate) (x : K) : ℂ :=
  (p.eval (C (x.2:ℂ))).eval ((x.1:ℝ):ℂ)

theorem value_add (p q : Bivariate) (x : K) :
    value (p+q) x = value p x + value q x := by simp [value]

theorem value_smul (c : ℂ) (p : Bivariate) (x : K) :
    value (c • p) x = c * value p x := by
  rw [value,eval_smul,eval_smul,smul_eq_mul]; rfl

theorem value_monomial (m j : ℕ) (x : K) :
    value (monomial j (X^m)) x = (x.2:ℂ)^j * ((x.1:ℝ):ℂ)^m := by
  rw [value,at_monomial,eval_smul,smul_eq_mul,eval_pow,eval_X]

@[elab_as_elim]
theorem bi_induction {motive : Bivariate → Prop}
    (mono : ∀ m j : ℕ, motive (monomial j (X^m)))
    (add : ∀ p q, motive p → motive q → motive (p+q))
    (smul : ∀ (c : ℂ) (p), motive p → motive (c • p)) (p : Bivariate) :
    motive p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add p q hp hq
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
    | monomial m c =>
      rw [show monomial m c = c • X^m from smul_X_eq_monomial.symm,← smul_monomial]
      exact smul _ _ (mono m j)

variable (u : Interaction) (r : Critical u)

def substitute (n : ℕ) : Bivariate →ₗ[ℂ] Test u :=
  Polynomial.lsum fun j => (lift u j).comp
    ((Stationary.scalarSection u).comp (aeval (empirical n)).toLinearMap)

theorem substitute_monomial (n j : ℕ) (q : ℂ[X]) :
    substitute u n (monomial j q) =
      lift u j (Stationary.scalarSection u (aeval (empirical n) q)) := by
  rw [substitute,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
  · rfl
  exact map_zero _

def point (n : ℕ) (z : Q) : K :=
  (reading n (region.read z halfDensity * phi z),region.calculus.value z Chern.label)

theorem substitute_at (n : ℕ) (p : Bivariate) (z : Q) :
    (substitute u n p).val.val z = value p (point n z) := by
  induction p using bi_induction with
  | mono m j =>
    rw [substitute_monomial,map_pow,aeval_X,lift_at,Stationary.scalar_at,value_monomial]
    simp only [point,Subalgebra.coe_pow,Pi.pow_apply,empirical_at]
  | add p q hp hq =>
    rw [map_add,value_add,← hp,← hq]
    rfl
  | smul c p hp =>
    rw [map_smul,value_smul,← hp]
    rfl

theorem substitute_power (n m j : ℕ) :
    universal u r (substitute u n (monomial j (X ^ m))) =
      coeff n m • monomial j (X ^ m) := by
  rw [substitute_monomial,map_pow,aeval_X,universal_lift,Stationary.physical_scalar,
    empirical_pow,smul_monomial]

#print axioms substitute_at
#print axioms substitute_power
end ADM.Quantum.GravStationary.Ordered
