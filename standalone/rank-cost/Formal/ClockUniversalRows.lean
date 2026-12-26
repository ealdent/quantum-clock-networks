import Formal.ClockUniversalBalance

/-!
Write each row of the five-vertex graph explicitly.
The two side words touch both the start and the joined
vertex. Only that vertex touches the written word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (f : Flags → ℂ)
theorem row_zero :
    graphForm f start = (f start-f onlyA)+(f start-f onlyB) := by
  simp [graphForm,difference,Offset.start,onlyA,onlyB,both,stored]

theorem row_first :
    graphForm f onlyA = (f onlyA-f start)+(f onlyA-f both) := by
  simp [graphForm,difference,Offset.start,onlyA,onlyB,both,stored]

theorem row_second :
    graphForm f onlyB = (f onlyB-f start)+(f onlyB-f both) := by
  simp [graphForm,difference,Offset.start,onlyA,onlyB,both,stored]

theorem row_join :
    graphForm f both = (f both-f onlyB)+(f both-f onlyA)+(f both-f stored) := by
  simp [graphForm,difference,Offset.start,onlyA,onlyB,both,stored]

theorem row_stored :
    graphForm f stored = f stored-f both := by
  simp [graphForm,difference,Offset.start,onlyA,onlyB,both,stored]

theorem legal (l : Flags) (h : valid l) :
    l=Offset.start ∨ l=onlyA ∨ l=onlyB ∨ l=both ∨ l=stored := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp [valid,Offset.start,onlyA,onlyB,both,stored] at *

end ClockNetwork.Universal
