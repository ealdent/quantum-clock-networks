import Formal.ClockApparatusMixture

/-!
Resolve the history space one dial pair and flag word
at a time. Every valid cell carries exactly one bank state
and pointer label. Invalid cells vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (p : Choice d) (l : Flags)
def cell (t : Space d X) :=
  if t.1=p ∧ t.2.1=l then answer A B p l t.2.2 else 0

theorem cell_row (q : Choice d) (m : Flags) :
    row (cell A B p l) q m = if q=p ∧ m=l then answer A B p l else 0 := by
  funext z
  simp only [row,cell]
  split <;> rfl

variable (v : Space d X → ℂ)
theorem pick_cell : dot (cell A B p l) v = dot (answer A B p l) (row v p l) := by
  rw [dot,Fintype.sum_prod_type,sum_eq_single p]
  · rw [Fintype.sum_prod_type,sum_eq_single l]
    · simp [cell,row,dot]
    · intro m _ h
      simp [cell,h]
    simp
  · intro q _ h
    simp [cell,h]
  simp

theorem pair_cell (q : Choice d) (m : Flags) :
    dot (cell A B p l) (cell A B q m) = if p=q ∧ l=m ∧ valid l then 1 else 0 := by
  rw [pick_cell,cell_row]
  split
  next h =>
    rcases h with ⟨rfl,rfl⟩
    by_cases e : valid l <;> simp [dot_self,answer_mass,e]
  next h =>
    have g : ¬ (p=q ∧ l=m ∧ valid l) := fun c => h ⟨c.1,c.2.1⟩
    simp [dot,g]

theorem invalid (h : ¬ valid l) : cell A B p l = 0 := by
  funext t
  simp [cell,answer,h]

theorem determine (u : Space d X → ℂ) (h : ∀ w, dot v w = dot u w) : v = u := by
  funext z
  have g := h (Meter.ket z)
  rw [← dual,← dual _ u] at g
  have k := (starRingEnd ℂ).injective g
  simpa [dot,Meter.ket] using k

end ClockNetwork.Universal
