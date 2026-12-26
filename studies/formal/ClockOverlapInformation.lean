import Formal.ClockOverlapReceipt

/-! The extra record has an operational price. The last unlit lamp
becomes readable. Two unlit lamps still have a common ambiguity. -/
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask)
variable {n : ℕ} {a : Mask n} {i : Fin n}

def Knows (a : Mask n) (w : World (Fin n)) (i : Fin n) :=
  ∀ w', view a w' = view a w → w'.source i = w.source i

theorem two_dark (d : a i = false) {j : Fin n} (e : a j = false) (ne : j ≠ i)
    (w : World (Fin n)) :
    view a (twin j (twin i w)) = view a w ∧ (twin j (twin i w)).source i = !w.source i := by
  constructor
  · refine Prod.ext ((unseen e _).trans (unseen d _)) ?_
    change obstructed (StillGround.flip j (StillGround.flip i w.source)) = _
    rw [reversed,reversed,Bool.not_not]
    rfl
  · simp [twin,StillGround.flip,Ne.symm ne]

theorem lit {w v : World (Fin n)} (h : view a v = view a w) (b : a i = true) :
    v.source i = w.source i := by
  have e : see a v = see a w := congrArg Prod.fst h
  simpa [b] using congrArg (fun r => Resident.read r i) e

theorem last (r : ∀ j, j ≠ i → a j = true) {w v : World (Fin n)} (h : view a v = view a w) :
    v.source i = w.source i := by
  by_contra ne
  have eq : v.source = StillGround.flip i w.source := by
    funext j
    by_cases t : j = i
    · subst j
      simp [StillGround.flip]
      cases x : v.source i <;> cases y : w.source i <;> simp [x,y] at ne ⊢
    · simpa [StillGround.flip,t] using lit h (r j t)
  have k : obstructed v.source = obstructed w.source := congrArg Prod.snd h
  rw [eq,reversed] at k
  cases x : obstructed w.source <;> simp [x] at k

theorem knows_iff (a : Mask n) (w : World (Fin n)) (i : Fin n) :
    Knows a w i ↔ a i = true ∨ ∀ j, j ≠ i → a j = true := by
  constructor
  · intro k
    by_cases t : a i = true
    · exact Or.inl t
    right
    intro j ne
    by_contra u
    have m := two_dark (a := a) (i := i) (by simpa using t) (j := j) (by simpa using u) ne w
    have g := (k _ m.1).symm.trans m.2
    cases z : w.source i <;> simp [z] at g
  · intro t v e
    exact t.elim (lit e) (fun h => last h e)

/-- Strict refinement of the actual reports, tested on arbitrary
alternative inputs. This includes the parity readout in both reports. -/
def Gain (a b : Mask n) (w : World (Fin n)) (i : Fin n) :=
  (∀ v, view b v = view b w → view a v = view a w) ∧
    ¬ Knows a w i ∧ Knows b w i

theorem information (a : Mask n) (i : Fin n) (d : a i = false) (w : World (Fin n)) :
    Gain a (StillGround.flip i a) w i ↔ ∃ j, j ≠ i ∧ a j = false := by
  have sub : sub a (StillGround.flip i a) := by
    intro j h
    have ne : j ≠ i := by rintro rfl; simp [d] at h
    simp [StillGround.flip,ne,h]
  have f (v) (h : view (StillGround.flip i a) v = view (StillGround.flip i a) w) :
      view a v = view a w := by
    have k := congrArg Prod.snd h
    refine Prod.ext ?_ k
    have e := congrArg (fun r => restrictTo a r.1) h
    simpa only [view,restore sub] using e
  rw [Gain,and_iff_right f]
  simp [knows_iff,StillGround.flip,d]

end ClockNetwork.Overlap.Wire
