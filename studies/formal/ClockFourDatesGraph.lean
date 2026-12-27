import Formal.ClockFourDatesCycles

/-!
A fourth label orthogonal to two members of a triangle cannot contribute an imaginary product. Two disjoint orthogonal pairs allow only the alternating cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)


theorem missing {i j : Fin 4} (e : (loopValue p F).im ≠ 0) (h : dot (F i) (F j) = 0) :
    p i ≠ j ∧ p j ≠ i := by
  constructor
  · intro b
    have x : loopValue p F = 0 :=
      prod_eq_zero (mem_univ i) (by rw [b,← dual (F i) (F j),h,map_zero])
    exact e (by rw [x,Complex.zero_im])
  intro b
  have x : loopValue p F = 0 := prod_eq_zero (mem_univ j) (by rw [b,h])
  exact e (by rw [x,Complex.zero_im])

theorem dangling (a : dot (F 0) (F 3) = 0) (b : dot (F 1) (F 3) = 0) :
    Isolated F turn := by
  refine ⟨different.1,fun p h k => ?_⟩
  rcases possibilities p with u|v
  · exact SparseCycle.real u F
  by_contra e
  rcases missing e a with ⟨c,d⟩
  rcases missing e b with ⟨r,s⟩
  exact (v.1 c r d s).elim h k

theorem alternating (a : dot (F 0) (F 1) = 0) (b : dot (F 2) (F 3) = 0) :
    Isolated F cross := by
  refine ⟨different.2,fun p h k => ?_⟩
  rcases possibilities p with u|v
  · exact SparseCycle.real u F
  by_contra e
  rcases missing e a with ⟨c,d⟩
  rcases missing e b with ⟨r,s⟩
  exact (v.2 c d r s).elim h k

theorem three (u : Normal F) : loopValue turn F =
    dot (F 0) (F 1) * dot (F 1) (F 2) * dot (F 2) (F 0) := by
  rw [loopValue,Fin.prod_univ_four]
  change dot (F 2) (F 0) * dot (F 0) (F 1) * dot (F 1) (F 2) * dot (F 3) (F 3) = _
  rw [u]
  ring

theorem four (F : Fin 4 → X → ℂ) : loopValue cross F =
    (dot (F 1) (F 2)*dot (F 0) (F 3)) *
      conj (dot (F 0) (F 2)*dot (F 1) (F 3)) := by
  rw [loopValue,Fin.prod_univ_four,map_mul,dual,dual]
  change dot (F 2) (F 0) * dot (F 3) (F 1) * dot (F 1) (F 2) * dot (F 0) (F 3) = _
  ring

end ClockNetwork.FourDates
