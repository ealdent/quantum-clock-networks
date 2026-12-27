import Formal.ClockTokenLaw
import Mathlib.Data.ZMod.Basic

/-!
Coordinates on a ring, used only to count outcomes of the symmetric
particle model. Clockwise and counterclockwise are interchangeable.
The particle position, a vertex of the ring, remains a quantum variable.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def pos (i j : ZMod n) := (j-i).val

variable {i j t : ZMod n}

omit [Fact (2 < n)] in
section

theorem pos_lt (i j : ZMod n) : pos i j < n := ZMod.val_lt _

omit [NeZero n] in
theorem pos_zero (i j : ZMod n) : pos i j = 0 ↔ i = j := by
  rw [pos,ZMod.val_eq_zero,sub_eq_zero,eq_comm]

omit [NeZero n] in
theorem here (i : ZMod n) : pos i i = 0 := (pos_zero ..).mpr rfl

omit [NeZero n] in
theorem pos_positive (e : i ≠ j) : 0 < pos i j := Nat.pos_of_ne_zero (mt (pos_zero ..).mp e)

theorem pos_rev (e : i ≠ j) : pos i j + pos j i = n := by
  have h : i-j ≠ 0 := sub_ne_zero.mpr e
  letI : NeZero (i-j) := ⟨h⟩
  unfold pos
  rw [← neg_sub i j,ZMod.val_neg_of_ne_zero]
  exact Nat.sub_add_cancel (ZMod.val_lt _).le

theorem pos_add (t i j : ZMod n) : pos t j = (pos t i + pos i j) % n := by
  rw [pos,pos,pos,← ZMod.val_add,show i-t+(j-i)=j-t by abel]

omit [NeZero n] in
theorem pos_reach (t : ZMod n) {k : ℕ} (h : k < n) : pos t (t+k) = k := by
  rw [pos,add_sub_cancel_left,ZMod.val_natCast_of_lt h]

theorem pos_inj (t : ZMod n) : Function.Injective (pos t) := by
  intro i j e; exact sub_left_inj.mp (ZMod.val_injective _ e)

theorem pos_eq (t i : ZMod n) : t + (pos t i : ZMod n) = i := by
  simp [pos]

omit [NeZero n] in
theorem pos_wrap {k : ℕ} (h : k < n) :
    (k+1) % n = k+1 ∨ (k+1 = n ∧ (k+1) % n = 0) := by
  rcases (show k+1 ≤ n from h).lt_or_eq with a|b
  · exact Or.inl (Nat.mod_eq_of_lt a)
  exact Or.inr ⟨b,by rw [b,Nat.mod_self]⟩

end

omit [NeZero n] in
theorem one_val : (1 : ZMod n).val = 1 := by
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (lt_trans (by decide) (Fact.out : 2 < n))]

omit [NeZero n] in
theorem diff (i : ZMod n) : i-1 ≠ i+1 := by
  intro e
  have z : ((2:ℕ) : ZMod n) = 0 := by
    have k : i = i+1+1 := (sub_eq_iff_eq_add.mp e)
    have l := add_left_cancel (show i + ((2:ℕ) : ZMod n) = i + 0 by
      push_cast
      rw [show (2:ZMod n)=1+1 by ring,← add_assoc,← k,add_zero])
    exact l
  have a := ZMod.val_natCast_of_lt (Fact.out : 2 < n)
  rw [z] at a; simp at a

omit [NeZero n] in
theorem next_pos (i : ZMod n) : pos i (i+1) = 1 := by
  rw [pos,add_sub_cancel_left,one_val]

omit [NeZero n] in
theorem next_ne (i : ZMod n) : i ≠ i+1 :=
  fun e => by have k := (pos_zero ..).mpr e; rw [next_pos] at k; contradiction

theorem forward (t i : ZMod n) :
    pos t (i+1) = pos t i+1 ∨ pos t i+1 = n ∧ pos t (i+1) = 0 := by
  rw [pos_add t i (i+1),next_pos]
  exact pos_wrap (pos_lt ..)

theorem backward (t i : ZMod n) :
    pos (i-1) t = pos i t+1 ∨ pos i t+1 = n ∧ pos (i-1) t = 0 := by
  have k : pos (i-1) i = 1 := by
    have e := next_pos (i-1)
    rw [sub_add_cancel] at e
    exact e
  rw [pos_add (i-1) i t,k,add_comm]
  exact pos_wrap (pos_lt ..)

theorem pred_step (e : t ≠ i) : pos t (i-1)+1 = pos t i := by
  have h := forward t (i-1)
  rw [sub_add_cancel] at h
  exact (h.resolve_right (fun z => e ((pos_zero ..).mp z.2))).symm

theorem succ_step (e : t ≠ i) : pos (i+1) t+1 = pos i t := by
  have h := backward t (i+1)
  rw [add_sub_cancel_right] at h
  exact (h.resolve_right (fun z => e.symm ((pos_zero ..).mp z.2))).symm

def graph (n : ℕ) [NeZero n] [Fact (2 < n)] : SimpleGraph (ZMod n) where
  Adj i j := j = i-1 ∨ j = i+1
  symm := by
    intro i j h
    rcases h with rfl|rfl
    · exact Or.inr (sub_add_cancel _ _).symm
    exact Or.inl (add_sub_cancel_right _ _).symm
  loopless i := by
    rintro (e|e)
    · exact next_ne i (eq_sub_iff_add_eq.mp e).symm
    exact next_ne i e

theorem track (n : ℕ) [NeZero n] [Fact (2 < n)] : Track (graph n) := by
  constructor
  · rintro P ⟨a,h⟩ step b
    have all (k : ℕ) : P (a+k) := by
      induction k with
      | zero => simpa
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact step _ _ ih (Or.inr rfl)
    simpa [pos_eq] using all (pos a b)
  intro v a b e h ne u r
  change a = v-1 ∨ a = v+1 at e
  change b = v-1 ∨ b = v+1 at h
  change u = v-1 ∨ u = v+1 at r
  rcases e with rfl|rfl <;> rcases h with rfl|rfl <;> tauto

end ClockNetwork.Circle
