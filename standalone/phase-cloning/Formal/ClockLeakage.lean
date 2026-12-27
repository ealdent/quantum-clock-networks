import Formal.ClockRadial

/-!
Testing an event on a subnormalized vector. Any lost mass may be
allocated to either outcome. Approximation by a multiple of the target
still bounds the squared error, with coefficient one on lost mass.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Readout

variable {X : Type} [Fintype X]

open Intervention
open scoped ComplexConjugate

theorem incomplete (P : X → Prop) {g u : X → ℂ} (hg : weight g = 1)
    {q : ℝ} (lo : hit P u ≤ q) (hi : hit (fun x => ¬ P x) u ≤ 1 - q) :
    (hit P g - q)^2 + Complex.normSq (dot g u) ≤ 1 := by
  rw [projected,partition P]
  rw [projected] at lo hi
  have a := total P g
  rw [hg] at a
  have b := positive (blockOf (fun x => ¬ P x) g)
  have d := (positive _).trans hi
  refine scalar _ _ _ _ (positive _) ((positive _).trans lo) (by linarith) (by linarith)
    ((cauchy ..).trans (mul_le_mul_of_nonneg_left lo (positive _))) ?_
  rw [← eq_sub_of_add_eq' a]
  exact (cauchy ..).trans (mul_le_mul_of_nonneg_left hi b)

theorem with_loss (P : X → Prop) {g u : X → ℂ} (hg : weight g = 1)
    {q : ℝ} (lo : hit P u ≤ q) (hi : hit (fun x => ¬ P x) u ≤ 1 - q) (c : ℂ) :
    (hit P g - q)^2 ≤ 1 - weight u + weight (fun x => u x - c * g x) := by
  rw [difference,hg,mul_one,mul_comm (conj c)]
  have r := Complex.normSq_nonneg (dot g u - c)
  rw [Complex.normSq_sub] at r
  linarith [incomplete P hg lo hi]

end ClockNetwork.Readout
