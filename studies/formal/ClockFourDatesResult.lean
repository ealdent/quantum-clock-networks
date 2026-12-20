import Formal.ClockFourDatesCalendar

/-!
Four distinct readings never beat the best triple in a shortest informative window. The exact score reaches the triple optimum precisely when all three central dates occur.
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

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}


theorem all (u : Orbit f) (y : Orbit g) (m : Mirror f g) (p : 0 < t)
    (k : Fintype.card X ≤ t+1) (q : Delayed f g t) (h : Inside r s t) :
    Value (f ∘ r) (g ∘ r) (prediction f r s t) ∧
    prediction f r s t ≤ center f t ∧ (prediction f r s t = center f t ↔ Covers r s t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have w := (LastWindow.classification u y m k p).mp q
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u k w.1
  rw [prediction,coverage h]
  split
  next e =>
    obtain ⟨a,b,d,l,i⟩ := ranks h
    have v : r ∘ Tuple.sort r =
        ![s,s+(date r 1-s),s+(date r 2-s),s+2*(n+1)] := by
      change date r = _
      rw [Nat.add_sub_of_le (by omega : s ≤ date r 1),Nat.add_sub_of_le (by omega : s ≤ date r 2)]
      funext j
      fin_cases j
      exacts [e.1,rfl,rfl,e.2]
    rw [and_iff_right e]
    exact ⟨endpoints c y m w.1 v (by omega) (by omega) (by omega), equality c w (by omega) _⟩
  next e =>
    have d : 1/2 < center f (n+1) :=
      lt_add_of_pos_right _ (div_pos (abs_pos.mpr w.2) (by positivity))
    exact ⟨omitted u y q h e,d.le,iff_of_false d.ne (fun l => e l.1)⟩

theorem clock (u : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m)
    (h : Inside r s (d-1)) :
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    let t := d-1
    Best (f ∘ r) (g ∘ r) (prediction f r s t) ∧
      prediction f r s t ≤ center f t ∧ (prediction f r s t = center f t ↔ Covers r s t) := by
  have b := SignWindow.clock u e
  have a := SignWindow.opposite u e
  have l := (LastWindow.cutoff b a (t:=d-1)).mpr (by rw [show 2*(d-1)+1=2*d-1 by omega];exact q)
  have z := all b a (SignWindow.mirror u e) (by omega) (by omega) l h
  exact ⟨z.1.original,z.2⟩

end ClockNetwork.FourDates
