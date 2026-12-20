import Formal.ClockCloningIntegrals

/-!
First and joint fidelities condition on a common success event sampled under the uniform prior. The reduction is exact for every operation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

namespace Operational

variable (F : J → Matrix3 d)

def acceptance := ∫ z, ∑ r, normOut (F r) (input d z) ∂RingHaar.uniform

def localFidelity :=
  (∫ z, ∑ r, firstMass (F r) z ∂RingHaar.uniform) / acceptance F

def jointFidelity :=
  (∫ z, ∑ r, jointMass (F r) z ∂RingHaar.uniform) / acceptance F

theorem acceptance_eq : acceptance F = Ensemble.probability (pieces F) := by
  rw [acceptance,integrate_sum _ (fun r => accepted_continuous (F r)),
    Ensemble.probability,mass_total]
  simp only [accepted_average,← sum_div]

theorem local_eq : localFidelity F = Ensemble.localScore (pieces F) := by
  rw [localFidelity,integrate_sum _ (fun r => local_continuous (F r)),acceptance_eq,
    Ensemble.localScore,Ensemble.single,Fintype.sum_prod_type,Ensemble.probability]
  simp only [first_total,← sum_div,pieces]
  have h := (Ensemble.dp d).ne'
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,← div_div]
  congr 1
  field_simp

theorem joint_eq : jointFidelity F = Ensemble.jointScore (pieces F) := by
  rw [jointFidelity,integrate_sum _ (fun r => joint_continuous (F r)),acceptance_eq,
    Ensemble.jointScore,Ensemble.both,Fintype.sum_prod_type,Ensemble.probability]
  simp only [joint_average,← sum_div,pieces]
  have h := (Ensemble.dp d).ne'
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,← div_div]
  congr 1
  field_simp

theorem pos (h : 0 < acceptance F) : 0 < Ensemble.amount (pieces F) := by
  rw [acceptance_eq,Ensemble.probability,lt_div_iff₀ (Ensemble.dp d),zero_mul] at h
  exact h

theorem bound (h : 0 ≤ a) (f : Contractive F) (g : 0 < acceptance F)
    (s : accuracy d a ≤ localFidelity F) :
    jointFidelity F ≤ optimum d a ∧
      (optimum d a ≤ jointFidelity F → acceptance F ≤ Cloning.success d a) := by
  rw [local_eq] at s
  rw [joint_eq,acceptance_eq]
  exact (Ensemble.best d h).2 _ _ (fit F f) (pos F g) s

end Operational

end ClockNetwork.Cloning
