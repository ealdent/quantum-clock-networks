import Formal.ClockOverlapPairGround

/-! Two optional local symmetries will be defined also on rows of
nonzero penalty. Their guard compares the physical cells up to the
local flag comparison. It reads no distant bit. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident
open Resident.Ring (back)
variable {n : ℕ}

/-- Use the flag comparison directly when the contact is known. -/
theorem flag_comparison (k : Fin n) (x : Word n) :
    compareCell (k,none) x = {x with flags := StillGround.flip k x.flags} := rfl

def sameCell (r : Row n) (k : Fin n) :=
  r.1.cell k = r.2.cell k ∨ (compareCell (k,none) r.1).cell k = r.2.cell k

def ready (i j : Fin n) (r : Row n) := sameCell r i ∧ sameCell r j

theorem key (r : Row n) (k : Fin n) :
    sameCell r k ↔ r.1.bit = r.2.bit ∧ r.1.field k = r.2.field k ∧
    r.1.field (back k) = r.2.field (back k) ∧ r.1.left k = r.2.left k ∧
    r.1.right k = r.2.right k := by
  simp only [sameCell,cell_iff,compareCell,StillGround.flip,if_true]
  cases r.1.flags k <;> cases r.2.flags k <;> simp

theorem accepts {i j : Fin n} {r : Row n} {k : Fin n}
    (l : sameCell r k) (a : k = i ∨ k = j) : consistent i j r k := by
  rw [key] at l
  rw [consistent]
  split
  · next e => exact (cell_iff _ _ _).mpr ⟨e,l⟩
  · exact ⟨a,l.2.2.2⟩

theorem enabled {i j : Fin n} (h : 2 ≤ n) (ne : i ≠ j) (r : Row n)
    (a : penalty i j r = 0) : ready i j r := by
  obtain ⟨x,y⟩ := r
  rcases (local_constraint h ne x y).mp a with rfl|rfl <;>
    simp [ready,key,compareCell]

theorem stable (i j : Fin n) (p : Knob n) (r : Row n) (k : Fin n) :
    sameCell ((coupled i j).move p r) k ↔ sameCell r k := by
  obtain ⟨l,_|(_|_)⟩ := p <;> simp only [key,coupled,cross,relabel,Equiv.coe_fn_mk,compareCell]
  all_goals by_cases e : k = l <;> simp [StillGround.flip,e]

theorem stable_guard (i j : Fin n) (p : Knob n) (r : Row n) :
    ready i j ((coupled i j).move p r) ↔ ready i j r := by
  rw [ready,ready,stable,stable]

theorem stays (i j : Fin n) (p : Knob n) (r : Row n) :
    agree i j ((coupled i j).move p r).1 ((coupled i j).move p r).2 =
      agree i j r.1 r.2 := by
  obtain ⟨k,_|(_|_)⟩ := p
  · have e : i = Equiv.swap i j k ↔ j = k := by
      rw [← (Equiv.swap i j).injective.eq_iff,Equiv.swap_apply_left,Equiv.swap_apply_self]
    by_cases t : j = k <;> simp [agree,coupled,cross,relabel,compareCell,StillGround.flip,e,t]
  · rfl
  · rfl

end ClockNetwork.Overlap.Pair
