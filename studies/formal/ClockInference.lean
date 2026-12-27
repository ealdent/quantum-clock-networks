import Formal.ClockBits
import Formal.ClockHands

/-!
Recover directions from inputs and the outputs that were actually
written. All clock labels, the root, colors and receipts are hidden.
A reversed apparent edge forces a run of equal inputs all the way
back to the actual root.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {p : ZMod n → Bool} {x y : Word (graph n) Bool} {t u i j k : ZMod n}

def candidate (p : ZMod n → Bool) (o : ZMod n → Option Bool) (i j : ZMod n) :=
  ∃ u y, Valid (run (parity (graph n)) p) u y ∧ sent y = o ∧ sees y j i

theorem visible (m : sent y = sent x) (k : ZMod n) : y k ≠ none ↔ x k ≠ none :=
  not_congr ((sent_none ..).symm.trans ((congrArg (· = none) (congrFun m k)).to_iff.trans
    (sent_none ..)))

theorem matching_edge (v : Valid (run (parity (graph n)) p) t x)
    (w : Valid (run (parity (graph n)) p) u y) (m : sent y = sent x)
    (s : sees x j i) (b : sees y i j) : p j = p i := by
  have a := previous v s
  have c := previous w b
  simp only [bit,m] at a c
  rw [a] at c
  cases hi : p i <;> cases hj : p j <;> cases h : (sent x i).getD false <;>
    simp [hi,hj,h] at c ⊢

theorem reversed_parent (v : Valid (run (parity (graph n)) p) t x)
    (w : Valid (run (parity (graph n)) p) u y) (m : sent y = sent x)
    (s : sees x j i) (b : sees y i j) (a : sees x i k) : sees y k i := by
  have r := (visible m i).mpr (sees_active a)
  have d := (visible m k).mpr (v.honest.cites a)
  refine (w.honest.pair k i (sees_adj a).symm d r).mpr fun g => ?_
  have e := w.single g b
  subst k
  exact (v.honest.pair j i (sees_adj s) (sees_active s) (v.honest.cites s)).mp s a

def axis (d : Bool) (t : ZMod n) : ZMod n ≃ Fin n :=
  if d then outCoord t else inCoord t

omit [Fact (2 < n)] in
theorem measure_eq (d : Bool) (t i : ZMod n) : (axis d t i).val = ticks d t i := by
  cases d <;> rfl

theorem trace_back (d : Bool) (v : Valid (run (parity (graph n)) p) t x)
    (s : sees x j (prev d j)) (e : prev d j ≠ t) :
    sees x (prev d j) (prev d (prev d j)) := by
  cases d
  · exact back_right v s e
  exact back_left v s e

theorem same_run (d : Bool) (v : Valid (run (parity (graph n)) p) t x)
    (w : Valid (run (parity (graph n)) p) u y) (m : sent y = sent x)
    (s : sees x j (prev d j)) (b : sees y (prev d j) j)
    (k : ZMod n) (short : ticks d t k ≤ ticks d t j) : p k = p j := by
  induction j using (measure (ticks d t)).wf.induction with
  | h j ih =>
    have ne : t ≠ j := by rintro rfl; exact s (v.empty _)
    have eq := matching_edge v w m s b
    have a := ticks_prev d ne
    have inj {i q} (e : ticks d t i = ticks d t q) : i = q :=
      (axis d t).injective (Fin.ext (by rwa [measure_eq,measure_eq]))
    rcases short.eq_or_lt with h|h
    · rw [inj h]
    rcases (show ticks d t k ≤ ticks d t (prev d j) by omega).eq_or_lt with e|e
    · rw [inj e,eq]
    have no : prev d j ≠ t := by intro z; rw [z,ticks_self] at e; omega
    have g := trace_back d v s no
    exact (ih _ (show ticks d t (prev d j) < ticks d t j by omega) g
      (reversed_parent v w m s b g) e.le).trans eq.symm

end ClockNetwork.Records
