import Formal.ClockCloningFullColumns

/-!
At even dimension both middle inputs are fully loaded. Comparing them isolates just one row, the exact tie.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

theorem distinct_iff : shiftAt d false ≠ shiftAt d true ↔ center d ≠ upper d := by
  constructor
  · intro h g
    apply h
    change label 0 0 (center d) = label 0 0 (upper d)
    rw [g]
  intro h g
  exact h (by simpa only [residue_tag] using congrArg residue g)

theorem classify (b : Bool) (q : ZMod d) :
    groupAt (shiftAt d b) q = chooseRow b q := by
  have w : ((shiftAt d b).val:ℝ) = ((residue (shiftAt d b)).val:ℝ) := by
    rw [value_tag,residue_tag]
  rw [wrap_rule w,residue_tag]
  have p := q.val_lt
  cases b
  · change (if q.val + (center d).val < d then stays q else wraps q) = majority q
    rw [center_val,middle,majority]
    split_ifs <;> first | rfl | omega
  change (if q.val + (upper d).val < d then stays q else wraps q) = other q
  rw [upper_val,other]
  split_ifs <;> first | rfl | omega

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem hit_difference (v : center d ≠ upper d) (b : Bool) (q : ZMod d) :
    hit (chooseRow b q) (center d) - hit (chooseRow b q) (upper d) =
      if q = upper d then sign b else 0 := by
  have e : (center d).val ≠ (upper d).val := fun t => v (ZMod.val_injective d t)
  have u := q.val_lt
  rw [center_val,upper_val,middle] at e
  have k : q = upper d ↔ q.val = d / 2 := by
    rw [← (ZMod.val_injective d).eq_iff,upper_val]
  cases b <;>
    simp only [chooseRow,Bool.false_eq_true,if_false,if_true,other,majority,k,sign] <;>
    split <;> simp only [hit,stays,wraps,mem_filter,mem_univ,true_and,center_val,upper_val,middle] <;>
    split_ifs <;> norm_num <;> omega

variable {F : J → Matrix3 d}

theorem branch_difference (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) (b : Bool) :
    (∑ r, ((packet (F r) (shiftAt d b)).load (center d) -
      (packet (F r) (shiftAt d b)).load (upper d))) =
      sign b * power F a (shiftAt d b) * perEntry a (upper d)^2 := by
  rw [power,mul_sum,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  let s := shiftAt d b
  simp only [Piece.load,← sum_sub_distrib,Piece.cell _ h (e r (shiftAt d b)),← sub_mul]
  have y : (packet (F r) s).group = chooseRow b := funext (classify b)
  simp only [show (packet (F r) (shiftAt d b)).group = _ from y,
    hit_difference v,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

end Unique

end ClockNetwork.Cloning
