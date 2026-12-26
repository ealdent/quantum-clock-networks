import Formal.ClockOverlapTriple

/-! A finite line of coexisting banks. Only indices inside the line
occur in the rules. The extrapolation through bank zero outside
the interval is an indexing convenience and carries no conditions. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

abbrev Line (n m : ℕ) := Fin m → Word n
variable [NeZero m] {s t : Line n m} {k : ℕ}

def bank (s : Line n m) (k : ℕ) := if a : k < m then s ⟨k,a⟩ else s 0
def window (s : Line n m) (k : ℕ) := (bank s k,bank s (k+1))

@[simp] theorem at_index (s : Line n m) (i : Fin m) : bank s i = s i := by
  simp [bank,i.isLt]

structure Valid (s : Line n m) : Prop where
  pairs : ∀ k, k+1 < m → Admitted (window s k)
  triples : ∀ k, k+2 < m → straight (bank s k) (bank s (k+1)) (bank s (k+2))

def label (s : Line n m) := side (window s 0)

theorem shared (h : 2 ≤ n) (a : Valid s) {k : ℕ} (u : k+1 < m) :
    side (window s k) = label s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have d := (agree h (a.pairs k (by omega)) (a.pairs (k+1) u)).mp (a.triples k u)
    exact d.symm.trans (ih (by omega))

theorem adjacent (h : 2 ≤ n) (a : Valid s) {k : ℕ} (u : k+1 < m) :
    bank s (k+1) = face (label s) (bank s k) := by
  rw [← shared h a u]
  exact follow h (a.pairs k u)

theorem same_world (h : 2 ≤ n) (a : Valid s) (i : Fin m) :
    (s i).data = (s 0).data := by
  have aux (k : ℕ) (u : k < m) : (bank s k).data = (s 0).data := by
    induction k with
    | zero => simp [bank,NeZero.pos m]
    | succ k ih => exact (other h (a.pairs k u)).2.symm.trans (ih (by omega))
  simpa using aux i i.isLt

def layout (b : Bool) (x : Word n) : Line n m := fun k => (face b)^[k.val] x

theorem layout_at (b : Bool) (x : Word n) (u : k < m) :
    bank (layout (m := m) b x) k = (face b)^[k] x := by simp [bank,u,layout]

theorem turns (h : 2 ≤ n) {x : Word n} (a : Good x.flags) (b : Bool) (k : ℕ) :
    Good ((face b)^[k] x).flags := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (other h (facing h ih b).1).1.1

theorem laid_out (h : 2 ≤ n) {x : Word n} (a : Good x.flags) (b : Bool) (u : k+1 < m) :
    Admitted (window (layout (m := m) b x) k) ∧ side (window (layout (m := m) b x) k) = b := by
  rw [window,layout_at b x (by omega),layout_at b x u,Function.iterate_succ_apply']
  exact facing h (turns h a b k) b

theorem works (h : 2 ≤ n) {x : Word n} (a : Good x.flags) (b : Bool) :
    Valid (layout (m := m) b x) := by
  refine ⟨fun k u => (laid_out h a b u).1,fun k u => ?_⟩
  have p := laid_out h a b (show k+1 < m by omega)
  have q := laid_out h a b (show k+2 < m by omega)
  exact (agree h p.1 q.1).mpr (p.2.trans q.2.symm)

theorem represents (h : 2 ≤ n) (a : Valid s) :
    s = layout (label s) (s 0) := by
  have aux (k : ℕ) (u : k < m) : bank s k = (face (label s))^[k] (s 0) := by
    induction k with
    | zero => simp [bank,NeZero.pos m]
    | succ k ih => rw [adjacent h a u,Function.iterate_succ_apply',ih (by omega)]
  funext i
  simpa [layout] using aux i i.isLt

theorem local_iff (h : 2 ≤ n) (l : 2 ≤ m) :
    Valid s ↔ Good (s 0).flags ∧ ∃ b, s = layout b (s 0) := by
  constructor
  · intro a
    have p : Good (bank s 0).flags := (a.pairs 0 l).1
    exact ⟨by simpa [bank,NeZero.pos m] using p,_,represents h a⟩
  · rintro ⟨g,b,r⟩
    exact r.symm ▸ works (m := m) h g b

end ClockNetwork.Overlap.Stack
