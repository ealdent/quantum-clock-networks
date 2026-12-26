import Formal.ClockWitnessExtract

/-!
A residue q splits into two ordinary energy differences.
A single energy can support at most max(q,d-q) coherent
contributors, with exactly d only for residue zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

def count (q : ZMod d) := max q.val (d-q.val)
def capacity (q : ZMod d) := (count q:ℝ)/d

theorem count_pos (q : ZMod d) : 0 < count q :=
  lt_of_lt_of_le (Nat.sub_pos_of_lt q.val_lt) (le_max_right ..)

theorem count_le (q : ZMod d) : count q ≤ d :=
  max_le q.val_lt.le (Nat.sub_le ..)

theorem count_lt {q : ZMod d} (p : q ≠ 0) : count q ≤ d-1 := by
  have h : q.val ≠ 0 := mt (ZMod.val_eq_zero q).mp p
  have e := q.val_lt
  unfold count;omega

omit [NeZero d] in
theorem count_zero : count (0:ZMod d) = d := by simp [count]

theorem cap_pos (q : ZMod d) : 0 < capacity q :=
  div_pos (by exact_mod_cast count_pos q) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))

theorem cap_le (q : ZMod d) : capacity q ≤ 1 :=
  (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))).mpr
    (by exact_mod_cast count_le q)

variable (q i : ZMod d)
def wraps (q : ZMod d) := univ.filter (fun i : ZMod d => i.val < q.val)
def stays (q : ZMod d) := univ.filter (fun i : ZMod d => q.val ≤ i.val)
def same (q i : ZMod d) := univ.filter (fun j : ZMod d => shift i (i-q) = shift j (j-q))

theorem wraps_card : (wraps q).card = q.val := by
  apply Nat.cast_injective (R:=ℝ)
  rw [wraps,← sum_boole, index_sum (fun i => if i < q.val then (1:ℝ) else 0),← sum_filter]
  have h : (range d).filter (fun i => i < q.val) = range q.val := by
    ext i; simp only [mem_filter,mem_range];have k := q.val_lt;omega
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem stays_card : (stays q).card = d-q.val := by
  have h := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i : ZMod d => i.val < q.val)
  simp only [not_lt,card_univ,ZMod.card] at h
  change (wraps q).card + (stays q).card = _ at h
  rw [wraps_card] at h;omega

theorem shift_eq :
    shift i (i-q) = if i.val < q.val then (d:ℝ)-q.val else -(q.val:ℝ) := by
  split
  next h =>
    refine (two_shifts q i).resolve_left (fun k => ?_)
    have p : (i.val:ℝ) < q.val := by exact_mod_cast h
    unfold shift at k
    linarith [Nat.cast_nonneg (α:=ℝ) (i-q).val]
  next h =>
    rw [shift,ZMod.val_sub (le_of_not_gt h),Nat.cast_sub (le_of_not_gt h)];ring

theorem group_size : (same q i).card ≤ count q := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  by_cases e : i.val < q.val
  · have k : same q i = wraps q := by
      ext j
      simp only [same,wraps,mem_filter,mem_univ,true_and,shift_eq,if_pos e]
      split <;> simp_all
    rw [k,wraps_card];exact le_max_left _ _
  have k : same q i = stays q := by
    ext j
    simp only [same,stays,mem_filter,mem_univ,true_and,shift_eq,if_neg e]
    by_cases b : j.val < q.val
    · rw [if_pos b,iff_false_intro (not_le.mpr b)]
      simp only [iff_false]
      intro a; apply h; linarith
    rw [if_neg b];simp [le_of_not_gt b]
  rw [k,stays_card];exact le_max_right _ _

end ClockNetwork.Witness
