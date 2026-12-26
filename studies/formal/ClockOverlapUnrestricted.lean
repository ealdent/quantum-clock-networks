import Formal.ClockOverlapExample

/-! Build the ring comparison on all pairs of wired words, including
arbitrary numbers of failed bonds and mismatched lamps. The cost is a
sum of local terms up to one constant. Tests for a comparison inspect
only the constraints whose sites are within one step of its ends. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident Finset Classical
open Pair (Row)
open Resident.Ring (back ahead gate faults bad)
variable {n : ℕ}

def cost (r : Row n) := (faults r.1.flags).card - 1 +
  ∑ k, (if atCell r k then 0 else 1 : ℕ)

theorem cheapest [NeZero n] (r : Row n) : cost r = 0 ↔ Admitted r := by
  rw [cost,Nat.add_eq_zero,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  have t := Ring.unavoidable r.1.flags
  have a : (faults r.1.flags).card - 1 = 0 ↔ Ring.Good r.1.flags := by unfold Ring.Good; omega
  simp [Admitted,a]

def patch (i j k : Fin n) := k = i ∨ k = j ∨ back k = i ∨ back k = j ∨ ahead k = i

def cross (i j : Fin n) (r : Row n) : Row n :=
  (compareCell (i,none) r.1,compareCell (j,none) r.2)

theorem twice (i j : Fin n) : Function.Involutive (cross i j) :=
  fun r => Prod.ext ((device n).twice (i,none) r.1) ((device n).twice (j,none) r.2)

theorem far (h : 2 ≤ n) (i j : Fin n) (r : Row n) (k : Fin n) (d : ¬ patch i j k) :
    atCell (cross i j r) k ↔ atCell r k := by
  simp only [patch,not_or] at d
  obtain ⟨a,b,c,t,e⟩ := d
  have l := here h (i,none) r.1 k a
  have w := here h (j,none) r.2 k b
  simp only [atCell,cross,l,w]
  simp [Pair.split,gate,bad,compareCell,StillGround.flip,a,b,c,t,e]

def passes (i j : Fin n) (r : Row n) :=
  gate r.1.flags i = true ∧ (r.1.flags i ≠ r.2.flags i ∨ r.1.flags j ≠ r.2.flags j) ∧
    ∀ k, patch i j k → atCell r k

def bond (i j : Fin n) (r : Row n) :=
  if passes i j r ∧ passes i j (cross i j r) then cross i j r else r

theorem returns (i j : Fin n) : Function.Involutive (bond i j) := by
  intro r
  by_cases t : passes i j r ∧ passes i j (cross i j r)
  · rw [show bond i j r = cross i j r from if_pos t,bond,twice i j r,if_pos t.symm]
  · simp [bond,t]

theorem retained (h : 2 ≤ n) {r : Row n} {i j : Fin n}
    (k : Admitted r) (a : passes i j r) (b : passes i j (cross i j r)) :
    Admitted (cross i j r) := by
  constructor
  · have t := Ring.preserves h i r.1.flags
    rw [Ring.link,if_pos a.1] at t
    exact t.trans k.1
  · intro l
    by_cases e : patch i j l
    · exact b.2.2 l e
    · exact (far h _ _ _ _ e).mpr (k.2 l)

end ClockNetwork.Overlap.RingPair
