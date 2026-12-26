import Formal.ClockOverlapAnchor

/-! Successive discrepancies along a spatial line are consecutive
ring positions. A block of at most n interfaces has no repeats. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

def offset (b : Bool) (i : Fin n) := if b then ahead i else back i

theorem moved (b : Bool) {x y : Word n} {i : Fin n} (k : x.flags i ≠ y.flags i) :
    (face b x).flags (offset b i) ≠ (face b y).flags (offset b i) := by
  cases b <;> simpa [face,offset,lift,turn] using k

theorem position (b : Bool) (i : Fin n) {k : ℕ} (u : k < n) :
    ((offset b)^[k] i).val =
      if b then (if i.val+k < n then i.val+k else i.val+k-n)
      else (if k ≤ i.val then i.val-k else i.val+n-k) := by
  induction k with
  | zero => cases b <;> simp
  | succ k ih =>
    specialize ih (by omega)
    rw [Function.iterate_succ_apply']
    cases b <;> simp only [offset,back,ahead,Fin.val_mk,Bool.false_eq_true,
      if_false,if_true] at * <;> split_ifs at * <;> omega

theorem separate (b : Bool) (i : Fin n) {j k : ℕ} (u : j < n) (v : k < n)
    (same : (offset b)^[j] i = (offset b)^[k] i) : j = k := by
  have e := congrArg Fin.val same
  rw [position b i u,position b i v] at e
  split_ifs at e <;> omega

variable [NeZero m] {s : Line n m}
def mark (s : Line n m) (k : ℕ) (i : Fin n) :=
  (bank s k).flags i ≠ (bank s (k+1)).flags i

theorem occurs (h : 2 ≤ n) (a : Valid s) {k : ℕ} (u : k+1 < m) :
    ∃ i, mark s k i := difference h (a.pairs k u)

theorem progression (h : 2 ≤ n) (a : Valid s) {k : ℕ} {i : Fin n} (d : mark s k i)
    (j : ℕ) (u : k+j+1 < m) : mark s (k+j) ((offset (label s))^[j] i) := by
  induction j with
  | zero => exact d
  | succ j ih =>
    obtain e := moved (label s) (ih (by omega) : mark s (k+j) _)
    rw [← adjacent h a (show k+j+2 < m by omega),← adjacent h a (show k+j+1 < m by omega)] at e
    rw [Function.iterate_succ_apply']
    exact e

theorem once (h : 2 ≤ n) (a : Valid s) {k j : ℕ} {i : Fin n}
    (d : mark s k i) (d' : mark s (k+j) i) (u : k+j+1 < m) (v : j < n) : j = 0 := by
  have k' := progression h a d j u
  apply separate (label s) i v (show 0 < n by omega)
  by_contra ne
  exact k' (RingPair.unique h (Ne.symm ne) (a.pairs (k+j) u) d')

end ClockNetwork.Overlap.Stack
