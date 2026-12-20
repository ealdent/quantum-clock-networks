import Formal.ClockStorageVisible

/-!
Compose translations of a finite distribution. Closeness adds
along a path, including integer steps in either direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

namespace Law
variable (p : Law I)
theorem still : p.closeBy 0 0 := by intro A t;simp

variable {p} {x y c d : ℝ}
theorem closeBy.add (h : p.closeBy x c) (g : p.closeBy y d) :
    p.closeBy (x+y) (c+d) := by
  intro A t
  rw [add_comm x y,← add_assoc]
  exact (abs_sub_le _ (p.mass A (t+y)) _).trans (add_le_add (h _ _) (g _ _))

theorem closeBy.neg (h : p.closeBy x c) : p.closeBy (-x) c := by
  intro A t
  rw [abs_sub_comm]
  simpa using h A (t+-x)

theorem closeBy.nat (h : p.closeBy x c) (n : ℕ) :
    p.closeBy (n*x) (n*c) := by
  induction n with
  | zero => simpa using p.still
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact ih.add h

theorem collect {x c : Y → ℝ} (h : ∀ i, p.closeBy (x i) (c i)) :
    p.closeBy (∑ i, x i) (∑ i, c i) := by
  suffices ∀ s : Finset Y, p.closeBy (∑ i ∈ s, x i) (∑ i ∈ s, c i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using p.still
  | @insert i s e ih =>
    rw [sum_insert e,sum_insert e]
    exact (h i).add ih
end Law

end ClockNetwork.Storage
