import Formal.ClockWitnessThreeMixed

/-!
For each residue keep the larger of the two ordinary
differences, breaking a tie in favor of the nonwrapping
part. A translated energy index compensates the difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

def majority (q : ZMod d) := if q.val ≤ d-q.val then stays q else wraps q
def difference (q : ZMod d) : ℝ :=
  if q.val ≤ d-q.val then -(q.val:ℝ) else (d:ℝ)-q.val
def middle (d : ℕ) := (d-1)/2
def center (d : ℕ) : ZMod d := (middle d:ℕ)
def translate (q : ZMod d) := q + center d

variable (q i : ZMod d)

theorem majority_card : (majority q).card = count q := by
  unfold majority count
  split
  · next h => rw [stays_card,max_eq_right h]
  · next h => rw [wraps_card,max_eq_left (le_of_not_ge h)]

theorem majority_shift (h : i ∈ majority q) : shift i (i-q) = difference q := by
  rw [majority] at h
  rw [shift_eq,difference]
  split at h
  · next k =>
      rw [stays,mem_filter] at h
      rw [if_neg (not_lt.mpr h.2),if_pos k]
  · next k =>
      rw [wraps,mem_filter] at h
      rw [if_pos h.2,if_neg k]

theorem center_val : (center d).val = middle d := by
  have g := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [center,ZMod.val_natCast_of_lt (by unfold middle;omega)]

theorem translated : ((translate q).val:ℝ) = (middle d:ℝ) - difference q := by
  rw [translate,ZMod.val_add,center_val,difference]
  have g := q.val_lt
  dsimp [middle]
  split
  · rw [Nat.mod_eq_of_lt (by omega),Nat.cast_add];ring
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),
    Nat.cast_add];ring

end ClockNetwork.Witness
