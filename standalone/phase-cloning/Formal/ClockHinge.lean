import Formal.ClockLocator

/-!
An on-site permutation toggles one receipt. It preserves the active set
and its own eligibility flag, including on records that fail other tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def toggle (a : Option Unit) : Option Unit := if a = none then some () else none

@[simp] theorem twice (a : Option Unit) : toggle (toggle a) = a := by
  cases a <;> rfl

@[simp] theorem toggled (a : Option Unit) : toggle a = none ↔ a ≠ none := by
  cases a <;> simp [toggle]

variable (r : Bool) (i j k : ZMod n) (x : Rows n)

def changeSlot (m : View (graph n) Unit i) : View (graph n) Unit i :=
  ⟨fun k => if k = go r i then toggle (m.val k) else m.val k,by
    intro k h
    dsimp only
    rw [if_neg (by rintro rfl; exact h (neighbor ..))]
    exact m.property k h⟩

def tap (x : Rows n) := Function.update x i
  ((x i).map fun a => (changeSlot r i a.1,a.2))

theorem replace_twice (m : View (graph n) Unit i) :
    changeSlot r i (changeSlot r i m) = m := by
  ext k
  by_cases a : k = go r i <;> simp [changeSlot,a]

@[simp] theorem tap_twice : tap r i (tap r i x) = x := by
  funext j
  by_cases a : j = i
  · subst j
    simp only [tap,Function.update_self]
    cases x i <;> simp [replace_twice]
  simp [tap,a]

theorem tap_other (a : j ≠ i) : tap r i x j = x j := Function.update_of_ne a ..

@[simp] theorem tap_off : tap r i x j = none ↔ x j = none := by
  by_cases a : j = i
  · subst j; simp [tap]
  rw [tap_other _ _ _ _ a]

theorem tap_slot (a : x i ≠ none) :
    slot (tap r i x) j k = if j = i ∧ k = go r i then toggle (slot x j k) else slot x j k := by
  by_cases b : j = i
  · subst j
    obtain ⟨⟨m,u⟩,h⟩ := Option.ne_none_iff_exists'.mp a
    simp [slot,tap,changeSlot,h]
  simp [slot,tap,b]

theorem tap_target (a : x i ≠ none) :
    sees (tap r i x) i (go r i) ↔ ¬ sees x i (go r i) := by
  rw [sees,sees,tap_slot _ _ _ _ _ a,if_pos ⟨rfl,rfl⟩,ne_eq,toggled]

theorem unchanged (d : ¬ (j = i ∧ k = go r i)) :
    sees (tap r i x) j k ↔ sees x j k := by
  by_cases a : x i = none
  · have h : tap r i x = x := by
      apply Function.update_eq_self_iff.mpr
      simp [a]
    rw [h]
  rw [sees,sees,tap_slot _ _ _ _ _ a,if_neg d]

@[simp] theorem retains : eligible r (tap r i x) j ↔ eligible r x j := by
  rw [eligible,eligible,ne_eq,tap_off,unchanged]
  rintro ⟨rfl,e⟩
  exact apart r j e.symm

theorem same_mark (S : Split n) : mark S r (tap r i x) = mark S r x := by
  unfold mark
  congr 1
  funext a
  simp [marked]

end ClockNetwork.OrderBell
