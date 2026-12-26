import Formal.ClockOverlapOperational

/-! Two consecutive bank comparisons do not by themselves align
a third bank. Forbid two discrepancies in one column of a triple.
This test is symmetric under reversal of the line of banks. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair Classical
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable {x y z : Word n}

def straight (x y z : Word n) :=
  ∀ i, x.flags i ≠ y.flags i → y.flags i = z.flags i

theorem symmetric : straight x y z ↔ straight z y x := by
  unfold straight
  constructor <;> intro h i d <;> by_contra e <;> exact d (h i (Ne.symm e)).symm

def face (b : Bool) : Word n ≃ Word n := if b then lift turn else (lift turn).symm

theorem follow (h : 2 ≤ n) (t : Admitted (x,y)) : y = face (side (x,y)) x := by
  have e := recover h t
  simpa [anchor,face,apply_ite,ite_apply] using congrArg Prod.snd e

theorem facing (h : 2 ≤ n) (a : Good x.flags) (b : Bool) :
    Admitted (x,face b x) ∧ side (x,face b x) = b := by
  have d : lift turn.symm x ≠ lift turn x :=
    fun t => (Ring.alternatives h _ a).2.2 (congrArg Word.flags t.symm)
  cases b
  · exact ⟨(RingPair.possibilities h _ _).mpr ⟨a,Or.inr rfl⟩,decide_eq_false d⟩
  · exact ⟨(RingPair.possibilities h _ _).mpr ⟨a,Or.inl rfl⟩,decide_eq_true rfl⟩

theorem difference (h : 2 ≤ n) (t : Admitted (x,y)) : ∃ i, x.flags i ≠ y.flags i := by
  by_contra! e
  obtain ⟨a,rfl|rfl⟩ := (RingPair.possibilities h _ _).mp t
  · exact (Ring.alternatives h _ a).1 (funext e).symm
  · exact (Ring.alternatives h _ a).2.1 (funext e).symm

theorem distinct (h : 2 ≤ n) (t : Admitted (x,y)) (u : Admitted (y,z)) :
    straight x y z ↔ z ≠ x := by
  constructor
  · rintro f rfl
    obtain ⟨i,d⟩ := difference h t
    exact d (f i d).symm
  · intro e i d
    by_contra k
    exact e ((RingPair.partner h u k).trans (RingPair.partner h (other h t).1 (Ne.symm d)).symm)

theorem agree (h : 2 ≤ n) (t : Admitted (x,y)) (u : Admitted (y,z)) :
    straight x y z ↔ side (x,y) = side (y,z) := by
  rw [distinct h t u]
  constructor
  · intro e
    exact invariant h _ _ t u ((exactly h t).mpr (no_return h t u e)).2
  · intro a e
    subst z
    rw [show side (y,x) = !side (x,y) from reverse_side h t] at a
    cases e : side (x,y) <;> simp [e] at a

/-- If the triple check is omitted, the same two banks admit both
a continuation and a reversal. Neither needs a different source. -/
theorem choices (h : 2 ≤ n) (t : Admitted (x,y)) :
    (∃ z, Admitted (y,z) ∧ straight x y z) ∧
    Admitted (y,x) ∧ ¬ straight x y x := by
  have a := (other h t).1
  obtain ⟨u,v⟩ := facing h a.1 (side (x,y))
  exact ⟨⟨_,u,(agree h t u).mpr v.symm⟩,a,fun k => (distinct h t a).mp k rfl⟩

end ClockNetwork.Overlap.Stack
