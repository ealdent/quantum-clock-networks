import Formal.ClockSiteCount

/-!
Every directed receipt occurs in exactly choose(n,3) pictures.
For adjacent endpoints the general propagation count collapses
to one direction because a vacant interval interrupts the other.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (i : ZMod n)

theorem forward_receipt (t : ZMod n) (g : Gap n) :
    sees (word t g) (i+1) i ↔ direct t g i (i+1) := by
  rw [word_sees]
  have h := arrow_prev t g (i+1)
  rw [add_sub_cancel_right] at h
  rw [h,direct,next_pos]
  have a := forward t i
  have b := margins g
  omega

theorem backward_receipt (t : ZMod n) (g : Gap n) :
    sees (word t g) i (i+1) ↔ Circle.reverse t g (i+1) i := by
  rw [word_sees,arrow_next,reverse_iff _ _ (next_ne i).symm]
  have h := backward t (i+1)
  rw [add_sub_cancel_right] at h
  by_cases a : t = i
  · subst i; simp only [here,not_lt_zero',false_and]
  have k := pos_positive (Ne.symm a)
  omega

theorem receipts (i j : ZMod n)
    (h : (∑ t, ∑ g : Gap n, if sees (word t g) i j then (1:ℕ) else 0) = n.choose 3) :
    picturesSum (fun x => bit (sees x i j)) = n.choose 3 := by
  have k (t : ZMod n) : ¬ sees (Circle.choose t none).val.2 i j :=
    fun a => sees_active a rfl
  rw [← h]
  simp only [picturesSum,Fintype.sum_option,bit,if_neg (k _),zero_add,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

theorem left_arrows :
    picturesSum (fun x => bit (sees x (i+1) i)) = n.choose 3 := by
  apply receipts
  rw [sum_comm]
  simp only [forward_receipt,fixed_direct,next_pos]
  rw [tally,Nat.add_sub_cancel]

theorem right_arrows :
    picturesSum (fun x => bit (sees x i (i+1))) = n.choose 3 := by
  apply receipts
  rw [sum_comm]
  simp only [backward_receipt,fixed_reverse,next_pos,back_tally,Nat.add_sub_cancel]

end ClockNetwork.EdgeBell
