import Formal.ClockCloningRows

/-!
For a maximal row both central input indices occur, except for
the tie at an even half-period. In that row exactly one occurs.
The two indices are counted with repetition in odd dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

def upper (d : ℕ) : ZMod d := ((d/2:ℕ):ZMod d)
def copies (q : ZMod d) : ℝ := if q.val = d-q.val then 1 else 2

theorem upper_val : (upper d).val = d/2 := by
  have g := NeZero.pos d
  rw [upper,ZMod.val_natCast_of_lt (by omega)]

theorem central (q : ZMod d) (G : Finset (ZMod d))
    (side : G = stays q ∨ G = wraps q) (h : G.card = Witness.count q) :
    (if center d ∈ G then (1:ℝ) else 0) + (if upper d ∈ G then 1 else 0) = copies q := by
  have p := NeZero.pos d
  rcases side with rfl|rfl
  · rw [stays_card,Witness.count] at h
    simp only [stays,mem_filter,mem_univ,true_and,center_val,upper_val,middle,copies]
    split_ifs <;> norm_num <;> omega
  rw [wraps_card,Witness.count] at h
  simp only [wraps,mem_filter,mem_univ,true_and,center_val,upper_val,middle,copies]
  split_ifs <;> norm_num <;> omega

def other (q : ZMod d) := if q.val < d-q.val then stays q else wraps q

theorem second_card (q : ZMod d) : (other q).card = Witness.count q := by
  unfold other Witness.count
  split
  next l => rw [stays_card,max_eq_right l.le]
  next l => rw [wraps_card,max_eq_left (not_lt.mp l)]

theorem two (q i : ZMod d) :
    (if i ∈ majority q then (1:ℝ) else 0) + (if i ∈ other q then 1 else 0) ≤ copies q := by
  by_cases e : q.val = d-q.val
  · rw [copies,if_pos e,majority,other,if_pos e.le,if_neg (not_lt.mpr e.ge)]
    simp only [stays,wraps,mem_filter,mem_univ,true_and]
    split_ifs <;> norm_num
    omega
  rw [copies,if_neg e]
  split_ifs <;> norm_num

end ClockNetwork.Cloning
