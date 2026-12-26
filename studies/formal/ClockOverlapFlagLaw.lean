import Formal.ClockOverlapTwoBits
import Formal.ClockOverlapOperational

/-! Connect the statistical problem to the actual register law.
The construction of a table with hard constraints fixes a hidden
sector only to witness feasibility. The zero-energy result below
sums over all sectors, with no such restriction. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Pair (Row)
open RingPair (Admitted instrument)

def words (x : Wire.Word n) (i j : Legal n) : Row n :=
  ({x with flags := i.val},{x with flags := j.val})

omit [NeZero n] in
theorem physical (h : 2 ≤ n) (x : Wire.Word n) (i j : Legal n) :
    Admitted (words x i j) ↔ j = shift i ∨ j = shift.symm i := by
  have eq (a b : Legal n) :
      ({x with flags := a.val} : Wire.Word n) = {x with flags := b.val} ↔ a = b := by
    exact ⟨fun v => Subtype.ext (congrArg Wire.Word.flags v),by rintro rfl; rfl⟩
  rw [words,RingPair.possibilities h]
  exact (and_iff_right i.property).trans (or_congr (eq j (shift i)) (eq j (shift.symm i)))

omit [NeZero n] in
theorem any_law (h : 2 ≤ n) (x : Wire.Word n) :
    OnCycle shift K ↔ ∀ i j, K i j ≠ 0 → Admitted (words x i j) := by
  simp only [physical h,OnCycle]
  exact ⟨fun t i j a => or_iff_not_imp_left.mpr fun u =>
    Classical.byContradiction (fun v => a (t i j u v)),fun t i j u v =>
    Classical.byContradiction (fun a => (t i j a).elim u v)⟩

def flags (f : Row n → ℂ) : Table (Legal n) := fun a b =>
  ∑ r, if r.1.flags = a.val ∧ r.2.flags = b.val then Complex.normSq (f r) else 0

def Uniform (K : Table (Legal n)) :=
  OnCycle shift K ∧ ∀ i j, K (shift i) (shift j) = K i j

variable {f : Row n → ℂ}

theorem ground (h : 2 ≤ n) (z : (instrument n).energy f = 0) :
    Uniform (flags f) := by
  obtain ⟨k,t⟩ := (RingPair.all_ground h f).mp z
  constructor
  · intro i j u v
    apply sum_eq_zero
    rintro ⟨x,y⟩ _
    split
    · rename_i e
      have a : ¬Admitted (x,y) := by
        intro r
        rcases ((RingPair.possibilities h _ _).mp r).2 with rfl|rfl
        · apply u
          exact Subtype.ext (e.2.symm.trans (congrArg turn e.1))
        · apply v
          exact Subtype.ext (e.2.symm.trans (congrArg turn.symm e.1))
      simp [k _ a]
    · rfl
  · intro i j
    have w := (RingPair.fixed_wave h t k).2.1
    unfold flags
    conv_lhs => rw [← Equiv.sum_comp (RingPair.both turn)]
    refine sum_congr rfl fun r _ => ?_
    change (if turn r.1.flags = turn i.val ∧ turn r.2.flags = turn j.val then
      Complex.normSq (f (RingPair.both turn r)) else 0) = _
    simp [show f (RingPair.both turn r) = f r from congrFun w r]

theorem constant (h : 2 ≤ n) (t : Uniform K) (a b : Legal n) :
    K a (shift a) = K b (shift b) ∧ K a (shift.symm a) = K b (shift.symm b) := by
  refine ⟨(Book.single h).constant (fun i => K i (shift i)) (fun i => t.2 _ _) a b,?_⟩
  apply (Book.single h).constant (fun i => K i (shift.symm i)) _ a b
  intro i
  simpa using t.2 i (shift.symm i)

end ClockNetwork.Overlap.Network
