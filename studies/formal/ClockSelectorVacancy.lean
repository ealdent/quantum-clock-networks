import Formal.ClockSelectorAbove

/-!
Competing states with a block of empty cells. Put both rings
in their lower mode there. All other cells are excited on B.
The interaction then charges precisely one unit per vacancy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

def emptyCell := pairWave P.g P.g
def filled (k : Cut m) (i : Fin m) :=
  if i.val < k.val then (cell P).vec true else emptyCell P
def trial (k : Cut m) := tensor (filled P k)

theorem empty_energy : Eigen (independentOp G) 2 (emptyCell P) := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact pair_energy _ _ _ _ _ P.base P.base

theorem empty_dot (b : Bool) : dot ((cell P).vec b) (emptyCell P) = 0 := by
  cases b <;> simp [cell,emptyCell,letter,pair_dot,disjoint P.toModes]

theorem filled_unit (k : Cut m) (i : Fin m) : dot (filled P k i) (filled P k i) = 1 := by
  rw [filled]
  split
  · exact ((cell P).orth true true).trans (if_pos rfl)
  rw [emptyCell,pair_dot]; simp [dot_self,P.low]

theorem trial_unit (k : Cut m) : weight (trial P k) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,trial,tensor_dot]
  simp [filled_unit]

theorem empty_bit (b : Bool) : bit (cell P) b (emptyCell P) = 0 := by
  rw [bit,outer_apply,empty_dot,zero_smul]

theorem empty_switch : difference (cell P) (emptyCell P) = 0 := by
  rw [difference,outer_apply,dot_sub_l,empty_dot,empty_dot,sub_zero,zero_smul]

omit [Fintype X] in
theorem silent (v : Fin m → X → ℂ) (F : Operator X) (i : Fin m) (p : F (v i) = 0) :
    onSite F i (tensor v) = 0 := by
  rw [at_coordinate,p]
  funext x
  rw [replace]; simp

theorem trial_bit (k : Cut m) (i : Fin m) (b : Bool) :
    (checkBit (cell P) i b).act (trial P k) =
      if b = true ∧ i.val < k.val then trial P k else 0 := by
  change onSite (bit (cell P) b) i (tensor _) = _
  by_cases h : i.val < k.val
  · have t : filled P k i = (cell P).vec true := if_pos h
    cases b
    · rw [if_neg (by simp)]
      apply silent
      rw [t,bit_vec,if_neg (by decide)]
    rw [if_pos ⟨rfl,h⟩,at_coordinate,show bit (cell P) true (filled P k i) =
      filled P k i from by simp [t,bit_vec],Function.update_eq_self]
    rfl
  rw [if_neg (by simp [h])]
  apply silent
  rw [filled,if_neg h,empty_bit]

theorem trial_leak (k : Cut m) (i : Fin m) :
    (leakage (cell P) i).cost (trial P k) = if i.val < k.val then 0 else 1 := by
  rw [Test.cost,leaks]
  split
  next h =>
    have a : accept (cell P) (filled P k i) = filled P k i := by
      rw [filled,if_pos h,accept_vec]
    rw [trial,at_coordinate,a,Function.update_eq_self,sub_self,(weight_zero _).mpr rfl]
  next h =>
    have a : accept (cell P) (filled P k i) = 0 := by
      rw [filled,if_neg h,accept,LinearMap.add_apply,empty_bit,empty_bit,add_zero]
    rw [show onSite (accept (cell P)) i (trial P k) = 0 from silent _ _ i a,sub_zero,trial_unit]

end ClockNetwork.Selection
