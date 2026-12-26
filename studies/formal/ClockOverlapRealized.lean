import Formal.ClockOverlapUnrestricted

/-! No valid edge is lost on lifting the local comparisons to the
unrestricted space. No invalid row can couple to a valid one. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident
open Pair (Row)
open Resident.Ring (back ahead gate)
variable {n : ℕ} {i j : Fin n} {r s : Row n}

theorem unique (h : 2 ≤ n) (ne : i ≠ j) (t : Admitted r)
    (a : r.1.flags i ≠ r.2.flags i) : r.1.flags j = r.2.flags j := by
  obtain ⟨x,y⟩ := r
  have p := partner h t a
  subst y
  simp [compareCell,StillGround.flip,Ne.symm ne]

theorem open_slot {k : Fin n} (t : Admitted r) (d : r.1.flags k ≠ r.2.flags k) :
    gate r.1.flags k = true := by
  have e := (t.2 k).1
  rw [if_neg d] at e
  exact e.1

theorem flips (ne : i ≠ j) (r : Row n) :
    ((cross i j r).1.flags i ≠ (cross i j r).2.flags i ↔ r.1.flags i = r.2.flags i) ∧
    ((cross i j r).1.flags j ≠ (cross i j r).2.flags j ↔ r.1.flags j = r.2.flags j) := by
  simp [cross,compareCell,StillGround.flip,ne,Ne.symm ne]

theorem succeeds (h : 2 ≤ n) (ne : i ≠ j) (a : Admitted r) (b : Admitted (cross i j r)) :
    passes i j r := by
  refine ⟨?_,?_,fun l _ => a.2 l⟩
  · by_cases u : r.1.flags i = r.2.flags i
    · have t := open_slot b ((flips ne _).1.mpr u)
      exact (Ring.gate_flip h i r.1.flags).symm.trans t
    · exact open_slot a u
  · by_contra! d
    exact ((flips ne _).2.mpr d.2) (unique h ne b ((flips ne _).1.mpr d.1))

def neighbour (i : Fin n) (b : Bool) := if b then ahead i else back i

theorem near (h : 2 ≤ n) (i : Fin n) (b : Bool) :
    i ≠ neighbour i b ∧ (neighbour i b = ahead i ∨ i = ahead (neighbour i b)) := by
  cases b
  · exact ⟨Ne.symm (Ring.sep h i).1,Or.inr (Ring.ahead_back i).symm⟩
  · exact ⟨Ne.symm (Ring.sep h i).2,Or.inl rfl⟩

def instrument (n : ℕ) : Law (Row n) (Fin n × Bool) :=
  ⟨cost,fun p => bond p.1 (neighbour p.1 p.2),fun _ => returns _ _⟩

theorem present (h : 2 ≤ n) (a : Admitted r) (b : Admitted s) (t : localPair r s) :
    ∃ p, (instrument n).move p r = s := by
  obtain ⟨i,j,d,_,l,v⟩ := t
  obtain ⟨e,rfl⟩ : ∃ e, j = neighbour i e := by
    rcases d with l|l
    · exact ⟨true,l⟩
    · exact ⟨false,by rw [l]; exact (Ring.back_ahead j).symm⟩
  have eq : s = cross i (neighbour i e) r := Prod.ext l v
  subst s
  have ne := (near h i e).1
  exact ⟨(i,e),if_pos ⟨succeeds h ne a b,succeeds h ne b (by rw [twice i _ r];exact a)⟩⟩

theorem inside (h : 2 ≤ n) (a : Admitted r) (p : Fin n × Bool) :
    let s := (instrument n).move p r
    Admitted s ∧ (s = r ∨ localPair r s) := by
  obtain ⟨i,e⟩ := p
  dsimp only [instrument,bond]
  split
  · next u =>
    exact ⟨retained h a u.1 u.2,Or.inr ⟨i,_,(near h i e).2,u.1.2.1,rfl,rfl⟩⟩
  · exact ⟨a,Or.inl rfl⟩

end ClockNetwork.Overlap.RingPair
