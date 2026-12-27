import Formal.ClockCloningPhysical

/-!
Place the two optimal arrays into actual Kraus operators. Each branch carries one ordinary integer shift, including for an even number of ticks.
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

def tag (d : ℕ) (b : Bool) : ZMod d := if b then upper d else center d
def shiftAt (d : ℕ) (b : Bool) : Shift d := label 0 0 (tag d b)

theorem residue_tag (b : Bool) : residue (shiftAt d b) = tag d b := by
  simp [shiftAt,cast]

theorem value_tag (b : Bool) : ((shiftAt d b).val:ℝ) = (tag d b).val := by
  rw [(level _ 0 0 (tag d b)).mp (show label 0 0 (tag d b) = shiftAt d b from rfl)]
  simp [Witness.shift]

theorem pick (b : Bool) (q i : ZMod d) (h : i ∈ chooseRow b q) :
    Witness.shift i (i-q) + ((q+tag d b).val:ℝ) = (tag d b).val := by
  cases b
  · change i ∈ majority q at h
    change Witness.shift i (i-q) + ((translate q).val:ℝ) = (center d).val
    rw [majority_shift _ _ h,translated,center_val]
    ring
  change i ∈ other q at h
  change Witness.shift i (i-q) + ((q+upper d).val:ℝ) = (upper d).val
  rw [shift_eq,ZMod.val_add,upper_val]
  have g := q.val_lt
  rw [other] at h
  split at h
  · rw [stays,mem_filter] at h
    rw [if_neg (not_lt.mpr h.2),Nat.mod_eq_of_lt (by omega),Nat.cast_add]
    ring
  rw [wraps,mem_filter] at h
  rw [if_pos h.2,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.cast_sub (by omega),Nat.cast_add]
  ring

def place (d : ℕ) [NeZero d] (a : ℝ) (b : Bool) : Matrix3 d :=
  fun i j k => if k = (i-j)+tag d b then (filters d a b).z (i-j) i else 0

theorem placed_shift (b : Bool) (i j k : ZMod d) (h : place d a b i j k ≠ 0) :
    label i j k = shiftAt d b := by
  unfold place at h
  split at h
  next e =>
    have g : i ∈ chooseRow b (i-j) := by
      by_contra t
      exact h ((filters d a b).off (i-j) i t)
    rw [level,value_tag,e]
    simpa only [sub_sub_cancel] using (pick b (i-j) i g).symm
  contradiction

end ClockNetwork.Cloning
