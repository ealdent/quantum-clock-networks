import Formal.ClockOverlapCycle

/-! Read an orientation from an undated pair. For fixed hidden data
it is the *entire* remaining information invariant under the contacts.
Swapping the names of the banks exchanges the two classes. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Resident Wire Classical
open Pair (Row)
open Resident.Ring (Mask turn Good Legal)
variable {n : ℕ} {X : Type} {r : Row n}

def side (r : Row n) := decide (r.2 = lift turn r.1)

theorem local_read (h : 2 ≤ n) (t : Admitted r) {i : Fin n} (k : r.1.flags i ≠ r.2.flags i) :
    side r = Ring.bad r.1.flags i := by
  have m := read h (x := r.1) (y := r.2) t k
  simp [side,← m]

theorem invariant (h : 2 ≤ n) : Matches (side (n := n)) := by
  rw [either h]
  intro z _
  change decide (z.2 = lift turn z.1) = decide (lift turn z.2 = lift turn (lift turn z.1))
  simp

theorem reverse_side (h : 2 ≤ n) (k : Admitted r) : side r.swap = !side r := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,t⟩ := (possibilities h _ _).mp k
  have d : lift turn x ≠ lift turn.symm x :=
    fun e => (Ring.alternatives h _ u).2.2 (congrArg Word.flags e)
  change decide (x = lift turn y) = !decide (y = lift turn x)
  rw [← (lift turn).symm_apply_eq]
  change lift turn x ≠ (lift turn).symm x at d
  change y = lift turn x ∨ y = (lift turn).symm x at t
  rcases t with rfl|rfl <;> simp [Ne.symm d]

def anchor (x : Word n) (a : Mask n) (b : Bool) : Row n :=
  let y := {x with flags := a}
  (y,if b then lift turn y else lift turn.symm y)

theorem anchor_ok (h : 2 ≤ n) (x : Word n) {a : Mask n} (t : Good a) (b : Bool) :
    Admitted (anchor x a b) := by
  rw [anchor,possibilities h]
  cases b <;> exact ⟨t,by simp⟩

theorem recover (h : 2 ≤ n) (t : Admitted r) :
    r = anchor r.1 r.1.flags (side r) := by
  obtain ⟨x,y⟩ := r
  simp only [anchor,side,decide_eq_true_eq]
  by_cases p : y = lift turn x
  · rw [if_pos p,p]
  · rw [if_neg p]
    exact Prod.ext rfl (((possibilities h _ _).mp t).2.resolve_left p)

theorem classes [NeZero n] (h : 2 ≤ n) {f : Row n → X} (t : Matches f) (k : Admitted r)
    (a : Legal n) : f r = f (anchor r.1 a.val (side r)) := by
  let g := fun v : Legal n => f (anchor r.1 v.val (side r))
  have m (v : Legal n) : g (Ring.Panel.shift v) = g v := by
    have eq := (either h f).mp t _ (anchor_ok h r.1 v.property (side r))
    refine Eq.trans ?_ eq.symm
    apply congrArg f
    unfold anchor
    cases side r
    · simp only [Bool.false_eq_true,if_false]
      exact Prod.ext rfl (((lift turn).symm_apply_apply {r.1 with flags := v.val}).trans
        ((lift turn).apply_symm_apply _).symm)
    · rfl
  exact (congrArg f (recover h k)).trans <|
    (Book.single h).constant g m ⟨r.1.flags,k.1⟩ a

end ClockNetwork.Overlap.RingPair
