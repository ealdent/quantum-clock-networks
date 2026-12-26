import Formal.ClockUniversalContrast

/-!
If two cells differ in either earlier flag, or on a
dial whose flag has not fired, some sharp contrast
separates them. This needs at least two labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d)
include d2
omit [NeZero d] in
theorem distinguishes (i : Bool) (p q : Choice d) (l m : Flags)
    (a : Offset.ready i l) (b : ¬ (Offset.ready i m ∧ dialAt i p = dialAt i q)) :
    ∃ x y, splitValue i x y p l ≠ splitValue i x y q m := by
  letI : Fact (1 < d) := ⟨d2⟩
  let x := dialAt i p
  have w : x ≠ x + 1 := by simp
  refine ⟨x,x+1,?_⟩
  have c : splitValue i x (x+1) p l = -1 := by
    change (if Offset.ready i l ∧ x ≠ x then (1:ℝ) else 0) -
      (if Offset.ready i l ∧ x ≠ x+1 then 1 else 0) = -1
    simp [w,a]
  rw [c]
  by_cases u : Offset.ready i m
  · have v : dialAt i q ≠ x := fun h => b ⟨u,h.symm⟩
    simp only [splitValue,mark,if_pos (And.intro u v)]
    split <;> norm_num
  simp [splitValue,mark,u]

variable (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
include t
theorem hidden (p q : Choice d) (l m : Flags)
    (g : l.1 ≠ m.1 ∨ l.2.1 ≠ m.2.1) (r s : Y → ℂ) :
    entry L T p q l m r s = 0 := by
  have e : ∃ i, ¬ (Offset.ready i l ↔ Offset.ready i m) := by
    rcases g with h | h
    · exact ⟨true,by simpa [Offset.ready] using h⟩
    exact ⟨false,by simpa [Offset.ready] using h⟩
  obtain ⟨i,e⟩ := e
  by_cases a : Offset.ready i l
  · obtain ⟨x,y,w⟩ := distinguishes d2 i p q l m a (fun v => e (iff_of_true a v.1))
    exact disjoint L T t i x y _ _ _ _ w r s
  have c : Offset.ready i m := by
    by_contra b
    exact e (iff_of_false a b)
  obtain ⟨x,y,w⟩ := distinguishes d2 i q p m l c (fun v => a v.1)
  exact disjoint L T t i x y _ _ _ _ (Ne.symm w) r s

theorem initial_cross (p q : Choice d) (g : p ≠ q) (r s : Y → ℂ) :
    entry L T p q start start r s = 0 := by
  have z : ∃ i, dialAt i p ≠ dialAt i q := by
    by_contra! f
    exact g (Prod.ext (f true) (f false))
  obtain ⟨i,z⟩ := z
  obtain ⟨x,y,h⟩ := distinguishes d2 i p q start start
    (by cases i <;> rfl) (fun b => z b.2)
  exact disjoint L T t i x y _ _ _ _ h r s

end ClockNetwork.Universal
