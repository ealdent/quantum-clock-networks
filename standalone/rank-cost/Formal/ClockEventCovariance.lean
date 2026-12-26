import Formal.ClockEventShuffle

/-!
Average one centered true label and one reported label
over all shuffles. There is only one common value for
the distinct-label terms. Its sign and size follow from
their sum and the value on the diagonal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

variable (S : Finset (ZMod d)) (i j k : ZMod d)
local notation "ρ" => fraction d S.card
def covariance :=
  ∑ π : Shuffle d, (tick S (π i) - ρ)*tick S (π j)
theorem diagonal_value : covariance S i i = reps d * spread ρ := by
  have z (x : ZMod d) : (tick S x - ρ) * tick S x = tick S x * (1-ρ) := by
    rcases tick_bit S x with g|g <;> rw [g] <;> ring
  simp only [covariance,z,← sum_mul,frequency,spread,mul_assoc]

theorem common_value (a : i ≠ j) (b : i ≠ k) : covariance S i j = covariance S i k := by
  symm
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ fun π => ?_
  change _ = (tick S ((π * Equiv.swap j k) i) - ρ) * tick S ((π * Equiv.swap j k) j)
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne a b,Equiv.Perm.mul_apply,Equiv.swap_apply_left]

theorem cancels : ∑ j, covariance S i j = 0 := by
  unfold covariance
  rw [sum_comm]
  have z (π : Shuffle d) : ∑ j, tick S (π j) = (S.card:ℝ) :=
    (Equiv.sum_comp π (tick S)).trans (tick_sum S)
  simp only [← mul_sum,z,← sum_mul,sum_sub_distrib,frequency,sum_const,card_univ,
    nsmul_eq_mul,reps,sub_self,zero_mul]

theorem unequal_value (a : i ≠ j) :
    ((d:ℝ)-1)*covariance S i j = -(reps d * spread ρ) := by
  have z := cancels S i
  rw [← add_sum_erase _ _ (mem_univ i),diagonal_value] at z
  have g : ∑ k ∈ rest i, covariance S i k = ((d:ℝ)-1)*covariance S i j := by
    rw [sum_eq_card_nsmul (b:=covariance S i j) (fun k e => common_value S i k j
      (Ne.symm (in_rest.mp e)) a),nsmul_eq_mul,size_rest]
    rfl
  unfold Tolerance.rest at g
  rw [g] at z
  linarith only [z]

theorem shuffled (P : ZMod d → ℝ) (a : ∑ j, P j = 1) :
    ((d:ℝ)-1)*(∑ j, covariance S i j * P j) = reps d * spread ρ * (d*P i-1) := by
  have g (j : ZMod d) : ((d:ℝ)-1)*(covariance S i j * P j) =
      reps d * spread ρ * ((if j=i then (d:ℝ)*P j else 0) - P j) := by
    by_cases w : j=i
    · rw [w,diagonal_value,if_pos rfl];ring
    rw [if_neg w,← mul_assoc,unequal_value _ _ _ (Ne.symm w)]
    ring
  rw [mul_sum]
  simp only [g,← mul_sum,sum_sub_distrib,a,sum_ite_eq',mem_univ,if_true]

end ClockNetwork.Event
