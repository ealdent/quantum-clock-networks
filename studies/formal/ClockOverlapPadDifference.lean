import Formal.ClockOverlapPadReading

/-! Compare actual physical cells. Two admissible boards may have
different values at one unspecified cell in each bank. No agreement
of the underlying lamps or rule for the differing cells is supplied. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Resident.Ring (Point ahead)
open Pair (Row)
variable {n : ℕ} [NeZero n] {r s : Row n} {i : Fin n}

def differs (i : Fin n) (p q : Point n) := ∀ j, cell p j ≠ cell q j ↔ j = i

omit [NeZero n] in
theorem symm {p q : Point n} (t : differs i p q) : differs i q p :=
  fun j => ne_comm.trans (t j)

theorem flip (h : 2 ≤ n) (p : Compact r) (q : Compact s) :
    differs i (physical r.1) (physical s.1) ↔ s.1 = compareCell (i,none) r.1 := by
  have f (j : Fin n) := cell_eq p.2.1 q.2.1 j
  constructor
  · intro t
    have d : One i r.1 s.1 := fun j e => (f j).mp (not_not.mp (mt (t j).mp e))
    obtain ⟨b,_,k⟩ := (one_iff h i _ _).mp d
    have l := stable p.1 q.1 (k _ (Ring.sep h i).2).2.1
    have w : r.1.right = s.1.right :=
      p.2.1.trans ((congrArg Book.blank b).trans q.2.1.symm)
    have e : r.1.flags i ≠ s.1.flags i := by
      intro g
      apply (t i).mpr rfl
      apply (f i).mpr
      have same := ((one_iff h _ _ _).mp d).2.1
      exact (cell_iff _ _ _).mpr ⟨g,b,congrFun same _,congrFun same _,congrFun l _,congrFun w _⟩
    exact (Pair.match_one h _ _ _).mpr ⟨d,e,congrFun l _,congrFun w _⟩
  · intro t j
    rw [ne_eq,not_congr (f j),t]
    by_cases g : j = i
    · subst j
      simp [cell_iff,compareCell,StillGround.flip]
    · exact iff_of_false (not_not.mpr (here h (i,none) r.1 j g).symm) g

theorem exchange (h : 2 ≤ n) (p : Compact r) : Compact r.swap := ⟨swap h p.1,p.2.2,p.2.1⟩

theorem flip_second (h : 2 ≤ n) (p : Compact r) (q : Compact s) :
    differs i (physical r.2) (physical s.2) ↔ s.2 = compareCell (i,none) r.2 :=
  flip h (exchange h p) (exchange h q)

def apart (z t : Board n) := ∃ i j, i ≠ j ∧ differs i z.1 t.1 ∧ differs j z.2 t.2

omit [NeZero n] in
theorem opposite {z t : Board n} (p : apart z t) : apart t z := by
  obtain ⟨i,j,e,u,v⟩ := p
  exact ⟨i,j,e,symm u,symm v⟩

theorem apart_of_contact (h : 2 ≤ n) (p : Compact r) (q : Compact s)
    (e : RingPair.localPair r s) : apart (board r) (board s) := by
  obtain ⟨i,j,d,_,l,k⟩ := e
  refine ⟨i,j,?_,(flip h p q).mpr l,(flip_second h p q).mpr k⟩
  rcases d with rfl|rfl
  · exact Ne.symm (Ring.sep h i).2
  · exact (Ring.sep h j).2

end ClockNetwork.Overlap.Pad
