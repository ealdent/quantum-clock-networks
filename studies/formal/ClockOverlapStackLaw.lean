import Formal.ClockOverlapAlternatives
import Formal.ClockOverlapBalance

/-! One time-independent array of penalties on wired words.
The two-bank term is the sum of the local cell costs already
constructed, up to the constant for the unavoidable seam failure.
The extra term tests just one column of three adjacent banks. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open Finset Classical
variable [NeZero n] [NeZero m]

def column (s : Line n m) (k : ℕ) (i : Fin n) : ℕ :=
  if mark s k i ∧ mark s (k+1) i then 1 else 0

def priceAt (s : Line n m) (k : ℕ) :=
  if k+1 < m then RingPair.cost (window s k) else 0

def tripleAt (s : Line n m) (k : ℕ) :=
  if k+2 < m then ∑ i, column s k i else 0

def costOf (s : Line n m) :=
  (∑ k ∈ range m, priceAt s k) + ∑ k ∈ range m, tripleAt s k

omit [NeZero n] in
theorem local_three (s : Line n m) (k : ℕ) :
    (∑ i, column s k i) = 0 ↔ straight (bank s k) (bank s (k+1)) (bank s (k+2)) := by
  simp [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),column,mark,straight]

theorem minimum (s : Line n m) : costOf s = 0 ↔ Valid s := by
  simp only [costOf,Nat.add_eq_zero,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_range]
  simp only [priceAt,tripleAt,ite_eq_right_iff,RingPair.cheapest,local_three]
  exact ⟨fun t => ⟨fun k u => t.1 k (by omega) u,fun k u => t.2 k (by omega) u⟩,
    fun a => ⟨fun k _ => a.pairs k,fun k _ => a.triples k⟩⟩

theorem achieved (h : 2 ≤ n) (l : 2 ≤ m) (i : Fin m)
    {x : Word n} (p : Good x.flags) (b : Bool) :
    ∃! s : Line n m, costOf s = 0 ∧ label s = b ∧ s i = x := by
  simp only [minimum]
  exact either_side h l i x p b

/-- A distribution-free dichotomy for knowledge of lamp answers.
This does not assert physical transitions between whole arrays. -/
theorem new_answer (h : 2 ≤ n) (l : 2 ≤ m) (x : Word n) :
    (∃ s t u : Line n m, ∃ i, costOf s = 0 ∧ costOf t = 0 ∧ costOf u = 0 ∧
      label s = label t ∧ label t = label u ∧
      (∀ k, t k = face true (s k) ∧ u k = face true (t k)) ∧
      Acquired s t x.data i ∧ ¬ Acquired u t x.data i ∧ ¬ Acquired t t x.data i) ↔ m < n := by
  simp only [minimum]
  constructor
  · rintro ⟨s,t,u,i,a,_,_,_,_,_,p,_⟩
    exact lt_of_not_ge fun r => saturated h r a t x.data i p
  · intro r
    exact ⟨_,_,_,_,shorter h l r x⟩

end ClockNetwork.Overlap.Stack
