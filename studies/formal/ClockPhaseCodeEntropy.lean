import Formal.ClockPhaseCodeBit

/-!
The Shannon entropy of the time label alone is bounded below
by log 28 in nats. Equality requires exactly 28 labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}

def entropy {A : Type} [Fintype A] (R : Rule levels a A) :=
  ∑ i, -(R.prob i) * Real.log (R.prob i)

variable {A : Type} [Fintype A] (R : Rule levels a A)
theorem marginal (i : A) :
    R.prob i * Real.log 28 ≤ -(R.prob i) * Real.log (R.prob i) := by
  have e := Real.log_le_log (R.positive i) (PhaseCode.upper R i)
  rw [one_div,Real.log_inv] at e
  rw [neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) (R.positive i).le

theorem lower : Real.log 28 ≤ entropy R := by
  have g := sum_le_sum (s:=univ) (fun i _ => marginal R i)
  rwa [← sum_mul,R.total,one_mul] at g

theorem equality (e : entropy R = Real.log 28) :
    (∀ i, R.prob i = 1/28) ∧ Fintype.card A = 28 := by
  have u : ∀ i, R.prob i = 1/28 := by
    intro i
    by_contra q
    have v := Real.log_lt_log (R.positive i) (lt_of_le_of_ne (PhaseCode.upper R i) q)
    rw [one_div,Real.log_inv] at v
    have d : R.prob i * Real.log 28 < -(R.prob i) * Real.log (R.prob i) := by
      rw [neg_mul,← mul_neg]
      exact mul_lt_mul_of_pos_left (by linarith) (R.positive i)
    have m := sum_lt_sum (fun j (_ : j ∈ univ) => marginal R j) ⟨i,mem_univ i,d⟩
    rw [← sum_mul,R.total,one_mul] at m
    exact e.not_gt m
  refine ⟨u,?_⟩
  have g := R.total
  simp only [u,sum_const,card_univ,nsmul_eq_mul] at g
  have v : (Fintype.card A:ℝ) = 28 := by linarith
  exact_mod_cast v

end ClockNetwork.PhaseCode
