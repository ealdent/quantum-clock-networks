import Formal.ClockOverlapSlope
import Formal.ClockOverlapReading

/-! Use the existing left pad as the witness. Require the same
ordinary-bond test on A and B. Its value is forced by the flags,
even at a uniform bank. No configuration is designated as first. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open RingPair (Admitted atCell)
open Resident.Ring (Mask back ahead)
variable {n : ℕ} [NeZero n] {r : Row n}

theorem shared (h : 2 ≤ n) (t : Admitted r) :
    ∃! b, Fits r.1.flags b ∧ Fits r.2.flags b := by
  have a := ends (b := r.1.flags 0) t.1
  have y : Ring.Good r.2.flags := (RingPair.other h t).1.1
  by_cases e : r.1.flags 0 = r.1.flags (back 0)
  · have d : r.2.flags 0 ≠ r.2.flags (back 0) := by
      intro f
      have u := (t.2 0).2 (by simp [Ring.bad,e])
      exact u (by rw [e,f])
    refine ⟨r.2.flags 0,⟨(ends t.1).mpr (fun g => (g e).elim),
      (ends y).mpr (fun _ => rfl)⟩,fun b p => ((ends y).mp p.2 d).symm⟩
  · refine ⟨r.1.flags 0,⟨a.mpr (fun _ => rfl),(ends y).mpr ?_⟩,
      fun b p => ((ends t.1).mp p.1 e).symm⟩
    intro d
    by_contra k
    have l := RingPair.unique h (Ne.symm (Ring.sep h 0).1) t (Ne.symm k)
    have eq : ∀ a b c : Bool, a ≠ b → c ≠ a → c = b := by decide
    exact d ((eq _ _ _ e k).trans l)

/-- Every condition uses one rung and its neighbours. The seam is
exempt from the two flag implications. The common pad has no input value. -/
def Local (r : Row n) := ∀ i : Fin n, atCell r i ∧ r.1.left i = r.1.left (ahead i) ∧
  (0 < i.val → r.1.flags i = r.1.left i → r.1.flags (back i) = r.1.left i) ∧
  (0 < i.val → r.2.flags i = r.1.left i → r.2.flags (back i) = r.1.left i)

theorem checked : Local r ↔ Admitted r ∧
    ∃ b, r.1.left = Book.blank b ∧ Fits r.1.flags b ∧ Fits r.2.flags b := by
  constructor
  · intro t
    have q : Book.strain r.1.left = 0 := by
      simp only [Book.strain,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i _ f => f (t i).2.1
    have f (i : Fin n) := Book.same _ q i 0
    have g : Fits r.1.flags (r.1.left 0) :=
      fun i l => by simpa only [f i] using (t i).2.2.1 l
    have k : Fits r.2.flags (r.1.left 0) :=
      fun i l => by simpa only [f i] using (t i).2.2.2 l
    exact ⟨⟨legal g,fun i => (t i).1⟩,_,funext f,g,k⟩
  · rintro ⟨u,b,k,g,l⟩ i
    simp only [k,Book.blank]
    exact ⟨u.2 i,trivial,g i,l i⟩

def setLeft (r : Row n) (p : Mask n) : Row n :=
  ({r.1 with left := p},{r.2 with left := p})

omit [NeZero n] in
theorem same_flags (h : 2 ≤ n) (p : Mask n) (t : Admitted r) : Admitted (setLeft r p) := by
  obtain ⟨x,y⟩ := r
  rw [RingPair.possibilities h] at t
  rw [setLeft,RingPair.possibilities h]
  rcases t with ⟨k,rfl|rfl⟩
  · exact ⟨k,Or.inl rfl⟩
  · exact ⟨k,Or.inr rfl⟩

theorem unique_pad (h : 2 ≤ n) (t : Admitted r) : ∃! p, Local (setLeft r p) := by
  obtain ⟨b,q,v⟩ := shared h t
  refine ⟨Book.blank b,checked.mpr ⟨same_flags h _ t,b,rfl,q⟩,?_⟩
  intro p u
  obtain ⟨_,c,e,w⟩ := checked.mp u
  exact e.trans (congrArg Book.blank (v c w))

theorem valid (t : Local r) : Admitted r := (checked.mp t).1

theorem swap (h : 2 ≤ n) (t : Local r) : Local r.swap := by
  obtain ⟨a,b,e,p,q⟩ := checked.mp t
  refine checked.mpr ⟨(RingPair.other h a).1,b,?_,q,p⟩
  obtain ⟨x,y⟩ := r
  rcases (RingPair.possibilities h x y).mp a with ⟨_,rfl|rfl⟩ <;> exact e

end ClockNetwork.Overlap.Pad
