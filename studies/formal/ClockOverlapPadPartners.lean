import Formal.ClockOverlapPadDifference

/-! Derive the two possible comparisons from the difference of
physical cells alone. Even adjacency of the differences follows. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire RingPair
open Resident.Ring (turn)
open Pair (Row)
variable {n : ℕ} [NeZero n] {r s : Row n} {i j : Fin n}

omit [NeZero n] in
theorem joins (h : 2 ≤ n) (p : Admitted r) (q : Admitted s) (ne : i ≠ j)
    (a : s.1 = compareCell (i,none) r.1) (b : s.2 = compareCell (j,none) r.2)
    (d : r.1.flags i ≠ r.2.flags i) :
    s = both turn r ∨ s = both turn.symm r := by
  have e : s.1 = r.2 := a.trans (RingPair.partner h p d).symm
  have k : s.2 ≠ r.1 := by
    intro t
    apply d
    rw [← t,b]
    simp [compareCell,StillGround.flip,ne]
  have u : Admitted (r.2,s.2) := by rw [← e]; exact q
  exact (show s = (r.2,s.2) from Prod.ext e rfl) ▸
    (no_return h (x := r.1) p u k)

theorem force (h : 2 ≤ n) (p : Compact r) (q : Compact s)
    (e : apart (board r) (board s)) : s = both turn r ∨ s = both turn.symm r := by
  obtain ⟨i,j,ne,u,v⟩ := e
  have a := (flip h p q).mp u
  have b := (flip_second h p q).mp v
  have x := valid p.1
  have y := valid q.1
  have f : Admitted (RingPair.cross i j r) :=
    (show s = RingPair.cross i j r from Prod.ext a b) ▸ y
  rcases (succeeds h ne x f).2.1 with d|d
  · exact joins h x y ne a b d
  · exact (joins h (other h x).1 (other h y).1 ne.symm b a (Ne.symm d)).imp
      (congrArg Prod.swap) (congrArg Prod.swap)

theorem derive (h : 2 ≤ n) (p : Compact r) (q : Compact s) :
    apart (board r) (board s) ↔ touch r s := by
  constructor
  · exact fun e => ((exactly h (valid p.1)).mpr (force h p q e)).2
  · exact fun e => e.elim (apart_of_contact h p q) (fun k => opposite (apart_of_contact h q p k))

theorem preserve (h : 2 ≤ n) (p : Compact r) (q : Compact s)
    (e : apart (board r) (board s)) :
    r.1.data = s.1.data ∧ side r = side s := by
  refine ⟨?_,RingPair.invariant h _ _ (valid p.1) (valid q.1) ((derive h p q).mp e)⟩
  rcases force h p q e with rfl|rfl <;> rfl

end ClockNetwork.Overlap.Pad
