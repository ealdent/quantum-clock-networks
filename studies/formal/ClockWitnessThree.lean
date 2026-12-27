import Formal.ClockWitnessBranches
import Formal.ClockWitnessOverlap

/-!
The score counts common time labels guessed correctly by
the memory. It includes all trials and all fallback reports.
The latter can add at most the leaked weight divided by d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

def outside (f : Slot d X → Slot d X → ℝ) :=
  (∑ x : X, ∑ j, f (.inr x) j) + ∑ i : ZMod d, ∑ x : X, f (.inl i) (.inr x)

theorem decompose (f : Slot d X → Slot d X → ℝ) :
    ∑ i, ∑ j, f i j = (∑ i, ∑ j, f (.inl i) (.inl j)) + outside f := by
  rw [Fintype.sum_sum_type]
  conv_lhs => lhs; arg 2; ext i; rw [Fintype.sum_sum_type]
  rw [sum_add_distrib,outside];ring

variable (A B : Family (ZMod d) X) (Q : Meter d Y) (u : (X × X) × Y → ℂ)

def branchScore (i j : Slot d X) := vote Q i j (branch (direct A) (inverse B) u i j)
def branchWeight (i j : Slot d X) := weight (branch (direct A) (inverse B) u i j)
def three := ∑ i, ∑ j, branchScore A B Q u i j

theorem sharp_score :
    ∑ i, ∑ j, branchScore A B Q u (.inl i) (.inl j) = score Q (tags A B u) := by
  simp only [branchScore,vote_sharp,sharp_branches,sum_ite_eq,mem_univ,if_true]
  rfl

theorem outside_weight : outside (branchWeight A B u) = weight u - population A B u := by
  have h := decompose (branchWeight A B u)
  unfold branchWeight at h
  rw [branch_total,branch_grid] at h
  exact eq_sub_of_add_eq' h.symm

theorem outside_le : outside (branchScore A B Q u) ≤ (weight u - population A B u) / d := by
  rw [← outside_weight,outside,outside,add_div]
  simp only [sum_div]
  refine add_le_add (sum_le_sum fun x _ => sum_le_sum fun j _ => vote_out Q j _ x)
    (sum_le_sum fun i _ => sum_le_sum fun y _ => ?_)
  rw [branchScore,vote_comm]
  exact vote_out Q _ _ y

theorem score_le_three : score Q (tags A B u) ≤ three A B Q u := by
  rw [three,decompose,sharp_score]
  exact le_add_of_nonneg_right (add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => vote_nn ..)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => vote_nn ..))

theorem three_le :
    three A B Q u ≤ score Q (tags A B u) + (weight u-population A B u)/d := by
  rw [three,decompose,sharp_score]
  exact add_le_add le_rfl (outside_le ..)

theorem no_leak (h : population A B u = weight u) :
    three A B Q u = score Q (tags A B u) := by
  refine le_antisymm ?_ (score_le_three ..)
  simpa only [h,sub_self,zero_div,add_zero] using three_le A B Q u

end ClockNetwork.Witness
