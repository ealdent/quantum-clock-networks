import Formal.ClockTwoReadWeak

/-!
Translate the rank-two obstruction to a finite list of integer comparisons. Only unordered pairs of different indices have to be checked.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}


def Distinct (v : Fin d → ℤ) :=
  ∀ i j k l : Fin d, i < j → k < l → i.val + j.val = k.val + l.val →
    v i + v j = v k + v l → i = k

theorem first {i j k l : Fin d} (a : i < j) (b : k < l)
    (e : ({i,j} : Finset (Fin d)) = {k,l}) : i = k := by
  have y : i ∈ ({k,l} : Finset (Fin d)) := e ▸ mem_insert_self i {j}
  have x : k ∈ ({i,j} : Finset (Fin d)) := e.symm ▸ mem_insert_self k {l}
  simp at x y
  omega

theorem distinct (h : 2 < d) (e : Ends v) (b : Fits v R)
    (a : Hidden v 2) : Distinct v := by
  intro i j k l p q u w
  apply first p q
  apply AlternatingSum.offset_unique (by decide : 0 < 2) h e b a
  · simp [p.ne]
  · simp [q.ne]
  · simpa [p.ne,q.ne] using u
  simpa [p.ne,q.ne] using w

theorem ordered (h : Distinct v) (b : Fits v R) (u : 4*R < D)
    {i j k l : Fin d} (a : i < j) (c : k < l)
    (e : GridRadius.code D v i + GridRadius.code D v j =
      GridRadius.code D v k + GridRadius.code D v l) :
    ({i,j} : Finset (Fin d)) = {k,l} := by
  let X := fun t : Bool => if t then i else j
  let Y := fun t : Bool => if t then k else l
  have t := (GridRadius.separate (X:=X) (Y:=Y) (D:=D) b (by
    rwa [Fintype.card_bool])).mp (by simpa [PhaseDrift.frequency,X,Y] using e)
  simp [GridRadius.pos,GridRadius.offset,X,Y] at t
  have m := h i j k l a c t.1 t.2
  have n : j = l := Fin.ext (by omega)
  rw [m,n]

end ClockNetwork.PairGrid
