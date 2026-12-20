import Formal.ClockExchangeReadConserve

/-!
All diagonal entries contribute the baseline of one half.
Only entries at swapped positions affect the decision
away from that baseline.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

theorem row (H F : Z → ℝ) (s : ℝ) (v : Mat (Z × Z)) (p : Z × Z) :
    (LinearMap.toMatrix' (reader H F s) * v) p p =
      (v p p + coeff H F s p * v p.swap p)/2 := by
  rw [Matrix.mul_apply]
  simp only [cell,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    mul_assoc,ite_mul,one_mul,zero_mul,← mul_sum,sum_ite_eq,mem_univ,if_true]

theorem expectation (H F : Z → ℝ) (s : ℝ) {v : Mat (Z × Z)} (h : State v) :
    BinaryStates.probability (reader H F s) v =
      (1+∑ p, (coeff H F s p * v p.swap p).re)/2 := by
  rw [BinaryStates.probability,Subsingleton.elim
    (fun a b : Z × Z => Classical.propDecidable (a=b)) (inferInstance : DecidableEq (Z × Z))]
  have a : ∑ p, v p p = 1 := h.normalized
  simp only [Matrix.trace,Matrix.diag_apply,row,← sum_div,sum_add_distrib,a,
    Complex.div_ofNat_re,Complex.add_re,Complex.one_re,Complex.re_sum]

def signal (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (p : Z × Z) :=
  |sin (angle F s p.1 p.2)| * ‖ρ p.1 p.2‖^2
def contrast (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := ∑ p, signal F ρ s p

theorem nonnegative (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    0 ≤ contrast F ρ s := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

end ClockNetwork.ExchangeRead
