import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A spectral proof of the finite-dimensional Gibbs variational inequality.
   p is the state spectrum, k the spectrum of the comparison operator and
   w the squared overlaps between their orthonormal eigenbases. -/
namespace InformationDual
open Real
variable {I : Type} [Fintype I]

theorem tangent (p k : ℝ) (hp : 0 ≤ p) :
    p * (k - log p) ≤ exp k - p := by
  rcases hp.eq_or_lt with e | h
  · rw [← e, zero_mul, sub_zero]
    exact (exp_pos k).le
  have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (exp_pos k) h)) hp
  rw [log_div (exp_pos k).ne' h.ne', log_exp, mul_sub p (_ / _), mul_div_cancel₀ _ h.ne'] at t
  linarith

theorem variational (p k : I → ℝ) (w : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (rows : ∀ i, ∑ j, w i j = 1) (cols : ∀ j, ∑ i, w i j = 1) :
    -(∑ i, p i * log (p i)) + (∑ i, ∑ j, w i j * (p i * k j))
        ≤ (∑ j, exp (k j)) - 1 := by
  have a : (∑ i, ∑ j, w i j * (p i * k j) - ∑ i, ∑ j, w i j * (p i * log (p i))) ≤
       (∑ i, ∑ j, w i j * exp (k j)) - ∑ i, ∑ j, w i j * p i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_sub] using
      mul_le_mul_of_nonneg_left (tangent (p i) (k j) (hp i)) (hw i j)
  have e : (∑ i, ∑ j, w i j * exp (k j)) = ∑ j, exp (k j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, cols, one_mul]
  rw [e] at a
  have r (b : I → ℝ) : (∑ i, ∑ j, w i j * b i) = ∑ i, b i := by
    simp only [← Finset.sum_mul, rows, one_mul]
  rw [r (fun i => p i * log (p i)), r p, total] at a
  linarith

/-- The normalized dual gives a linear penalty for every excess overlap.
    The last two hypotheses are the trace comparison and the decomposition
    of the block expectation in the chosen eigenbases. -/
theorem fidelity_certificate {E : Type} [Fintype E]
    (p k : I → ℝ) (w : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (rows : ∀ i, ∑ j, w i j = 1) (cols : ∀ j, ∑ i, w i j = 1)
    (edge lower actual : E → ℝ) (he : ∀ e, 0 ≤ edge e)
    (hf : ∀ e, lower e ≤ actual e)
    (cost conditional : ℝ)
    (partitionBound : ∑ j, exp (k j) ≤ 1)
    (accounting : (∑ i, ∑ j, w i j * (p i * k j)) =
      -conditional - cost + ∑ e, edge e * (actual e - lower e)) :
    -(∑ i, p i * log (p i)) - conditional ≤ cost ∧
    -(∑ i, p i * log (p i)) - conditional + (∑ e, edge e * (actual e - lower e))
      + (1 - ∑ j, exp (k j)) ≤ cost := by
  have a := variational p k w hp total hw rows cols
  rw [accounting] at a
  have b : 0 ≤ ∑ e, edge e * (actual e - lower e) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (he e) (sub_nonneg.mpr (hf e))
  constructor <;> linarith

#print axioms tangent
#print axioms variational
#print axioms fidelity_certificate
end InformationDual
