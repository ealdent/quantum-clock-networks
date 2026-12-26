import Formal.ClockOverlapPairMotion

/-! Grant the resident both notebooks and both new pointers.
Compute exactly what this complete joint reading can distinguish. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident
open Resident.Ring (Mask)
variable {n : ℕ} {i j : Fin n}

def together (r : Row n) (w : World (Fin n)) := (view r.1.flags w,view r.2.flags w)
def combined (r : Row n) (l : Fin n) := r.1.flags l || r.2.flags l

theorem physical_read [NeZero n] (h : 2 ≤ n) (ne : i ≠ j) {r : Row n} (k : penalty i j r = 0) :
    (r.1.record,r.2.record) = together r r.1.data := by
  rw [readout,readout,← (same_input h ne k).1]
  rfl

theorem equal {a : Mask n} {w v : World (Fin n)} :
    view a v = view a w ↔
    v.left = w.left ∧ v.right = w.right ∧ obstructed v.source = obstructed w.source ∧
      ∀ l, a l = true → v.source l = w.source l := by
  constructor
  · intro e
    exact ⟨congrArg (fun z => z.1.left) e,congrArg (fun z => z.1.right) e,
      congrArg Prod.snd e,fun _ => lit e⟩
  · rintro ⟨l,r,t,k⟩
    refine Prod.ext (Report.ext rfl l r ?_) t
    funext i
    cases d : a i
    · simp [view,see,ink,d,l,r]
    · simp [view,see,d,k i d,l,r]

theorem union_test (r : Row n) (w v : World (Fin n)) :
    together r v = together r w ↔ view (combined r) v = view (combined r) w := by
  rw [together,together,Prod.mk.injEq,equal,equal,equal]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,_,_,_,e⟩
    refine ⟨a,b,c,fun i k => ?_⟩
    exact (Bool.or_eq_true _ _ |>.mp k).elim (d i) (e i)
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,b,c,fun i k => d i (by simp [combined,k])⟩,
      a,b,c,fun i k => d i (by simp [combined,k])⟩

/-- Test every alternative input, without assigning names to subjects.
Both banks and the parity of the hidden source are visible. -/
def LearnedBoth (s r : Row n) (w : World (Fin n)) (i : Fin n) :=
  (∀ v, together r v = together r w → together s v = together s w) ∧
  (∃ v, together s v = together s w ∧ v.source i ≠ w.source i) ∧
  (∀ v, together r v = together r w → v.source i = w.source i)

theorem joint_iff (s r : Row n) (w : World (Fin n)) (i : Fin n) :
    LearnedBoth s r w i ↔ Gain (combined s) (combined r) w i := by
  simp only [LearnedBoth,union_test,Gain,Knows]
  push_neg
  rfl

theorem still (r : Row n) (w : World (Fin n)) (i : Fin n) : ¬ LearnedBoth r r w i := by
  rintro ⟨_,⟨v,e,k⟩,t⟩
  exact k (t v e)

end ClockNetwork.Overlap.Pair
