import Formal.ClockFiniteLadderStair

/-!
After restoring endpoints, all levels are on one
explicit integer grid. Its denominator need not be the
least possible one. Both spectra use the same mesh.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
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


def grid (b K : ℕ) (o l : Fin d) := label b K l - label b K o

def leftLevel (b K : ℕ) (o l : Fin d) := BandDetune.normalized (stair b K) o l
def rightLevel (b K : ℕ) (o l : Fin d) (i : Fin d) := (l.val:ℝ) - leftLevel b K o l i

theorem label_lt (p : 0 < K) (g : 1 < b) {i j : Fin d} (h : i < j) :
    label b K i < label b K j := by
  have e := strict d p g h
  rw [stair,stair,div_lt_div_iff_of_pos_right (positive d p g)] at e
  exact_mod_cast e

theorem step (p : 0 < K) (g : 1 < b) {o l i : Fin d} (s : o < l) (h : o ≤ i) :
    (grid b K o l:ℝ) * leftLevel b K o l i =
      ↑((label b K i - label b K o) * l.val) := by
  have u := label_lt p g s
  have a : label b K o ≤ label b K i :=
    (show StrictMono (label (d:=d) b K) from fun _ _ => label_lt p g).monotone h
  have y := positive d p g
  have z : (label b K l : ℝ) - label b K o ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast u.ne'
  rw [grid,leftLevel,BandDetune.normalized,stair,stair,stair,Nat.cast_mul,Nat.cast_sub a,Nat.cast_sub u.le,
    ← sub_div,← sub_div]
  field_simp

theorem mesh (p : 0 < K) (g : 1 < b) {o l : Fin d} (s : o < l)
    (h : ∀ i, i ∈ Set.Icc o l) :
    0 < grid b K o l ∧ ∀ i, ∃ x y : ℕ,
      (grid b K o l:ℝ) * leftLevel b K o l i = x ∧
      (grid b K o l:ℝ) * rightLevel b K o l i = y := by
  refine ⟨Nat.sub_pos_of_lt (label_lt p g s),fun i => ?_⟩
  have m : StrictMono (label (d:=d) b K) := fun _ _ => label_lt p g
  have a := m.monotone (h i).1
  have q := m.monotone (h i).2
  refine ⟨_,(label b K l - label b K i) * l.val,step p g s (h i).1,?_⟩
  rw [rightLevel,mul_sub,step p g s (h i).1,grid,Nat.cast_sub (a.trans q),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub a,Nat.cast_sub q]
  ring

end ClockNetwork.FiniteLadder
