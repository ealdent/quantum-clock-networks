import LapseFirstRemainder
import LapseFirstGradient

/-! # Summing the bounded parts of the differentiated tests -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {l m : R} (P : Patch l m)

open Band (r r_pos)

theorem bound_op {a b f g B : ℝ} (n : ℕ) (h₁ : |f| ≤ B) (h₂ : |g| ≤ B) :
    |1/r n * (a*f - b*g)| ≤ (|b| + |a|) / r n * B := by
  rw [abs_mul,abs_of_nonneg (one_div_nonneg.mpr (r_pos n).le)]
  have h := abs_sub (a*f) (b*g)
  rw [abs_mul,abs_mul] at h
  refine (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))))
    (one_div_nonneg.mpr (r_pos n).le)).trans_eq ?_
  ring

theorem minor {A : R →ₗ[ℝ] ℝ} (ha : ∀ p, A p ^ 2 ≤ avg (p*p))
    {B : ℝ} (hb : 0 ≤ B) (f g : ℕ → ℝ) (h₁ : ∀ n, |f n| ≤ B)
    (h₂ : ∀ n, |g n| ≤ B) (N : ℕ) :
    |pairSum (fun n => 1/r n * (A (sx P n)*f n - A (cx P n)*g n)) N| ≤
      (N:ℝ) * (2 * (2 * (2*P.K + 2) * B)) := by
  apply pair_bound
  intro m
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun n _ => (bound_op n (h₁ n) (h₂ n)).trans
    (mul_le_mul_of_nonneg_right (bill_edge P A n) hb))).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bill_total P ha m) (by norm_num)) hb

#print axioms bound_op
#print axioms minor

end ADM.LapseShell.First
