import Formal.ClockWitnessRange

/-!
Ensemble weights can be absorbed into the vectors. The same
quantitative bound then holds for mixtures, including stationary
mixtures of different energies of the interacting Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ a : ℝ}
variable (f : Ladder F A B E δ) (p : δ ≠ 0) (h : 0 ≤ a) (hd : 1 < d)
variable (H : Operator Y) (Q : Meter d Y)

include f p h hd
theorem linear_bound (u : (X × X) × Y → ℂ) (z : success A B u = weight u) (r : ℝ) :
    guess A Q u ≤ intercept d a * (weight u + a * (error (joined F H) r u / δ^2)) := by
  obtain ⟨w,rfl⟩ := (agrees_iff _ _ _ hd).mp z
  have k := cost_bound f H (r-E) w
  rw [add_sub_cancel,mul_comm] at k
  rw [guess_score,state_mass]
  refine (support_line a h Q w).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (sq_pos_of_ne_zero p)).mpr k) h)) (intercept_pos a h).le

variable {I : Type} [Fintype I] (u : I → (X × X) × Y → ℂ)
variable (r : I → ℝ) (n : ∑ i, weight (u i) = 1) (z : ∑ i, success A B (u i) = 1)

include n z
theorem mixed_limit (k : ∑ i, error (joined F H) (r i) (u i) ≤ budget d δ a) :
    ∑ i, guess A Q (u i) ≤ score (pointer d).detector (record d a) := by
  have b := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (fun i _ => sub_nonneg.mpr (upper A B (u i)))).mp (by rw [sum_sub_distrib,n,z,sub_self])
  have l := sum_le_sum (s:=univ) (fun i j =>
    linear_bound f p h hd H Q (u i) (sub_eq_zero.mp (b i j)).symm (r i))
  rw [← mul_sum,sum_add_distrib,n,← mul_sum,← sum_div] at l
  rw [on_line a h]
  refine l.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ h)) (intercept_pos a h).le)
  rw [div_le_iff₀ (sq_pos_of_ne_zero p),mul_comm]
  exact k

theorem mixed_ceiling (V : Operator ((X × X) × Y)) (b : BoundedBy V (budget d δ a))
    (g : ∀ i, Eigen (joined F H+V) (r i) (u i)) :
    ∑ i, guess A Q (u i) ≤ score (pointer d).detector (record d a) := by
  apply mixed_limit f p h hd H Q u r n z
  calc
    _ ≤ ∑ i, budget d δ a * weight (u i) := by
      refine sum_le_sum fun i _ => ?_
      rw [size_on_state _ V _ _ (g i)]
      exact b _
    _ = _ := by rw [← mul_sum,n,mul_one]

end ClockNetwork.Witness
