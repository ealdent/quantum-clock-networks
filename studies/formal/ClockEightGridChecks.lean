import Formal.ClockEightGridWitness

/-!
A subset of the ordering and pair-sum constraints, used only as necessary conditions in the search at denominator four.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EightGrid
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

open FiniteLadder (OnGrid)
open GridRadius (code)


def passes (w : Fin 8 → ℤ) : Prop :=
    w 0+w 7 ≠ w 1+w 6 ∧
    w 0+w 7 ≠ w 2+w 5 ∧
    w 0+w 7 ≠ w 3+w 4 ∧
    w 0+w 4 ≠ w 1+w 3 ∧
    w 3+w 7 ≠ w 4+w 6 ∧
    w 0+w 6 ≠ w 1+w 5 ∧
    w 1+w 7 ≠ w 2+w 6 ∧
    w 0+w 5 ≠ w 2+w 3 ∧
    w 2+w 7 ≠ w 4+w 5 ∧
    w 1+w 5 ≠ w 2+w 4 ∧
    w 0+w 6 ≠ w 2+w 4 ∧
    w 4+w 7 ≠ w 5+w 6 ∧
    w 2+w 7 ≠ w 3+w 6 ∧
    w 2+w 5 ≠ w 3+w 4 ∧
    w 0+w 3 ≠ w 1+w 2 ∧
    w 2+w 6 ≠ w 3+w 5 ∧
    w 1+w 7 ≠ w 3+w 5 ∧
    w 1+w 6 ≠ w 3+w 4 ∧
    w 1+w 6 ≠ w 2+w 5 ∧
    w 0+w 5 ≠ w 1+w 4 ∧
    w 1 < w 2 ∧
    w 2 < w 3 ∧
    w 4 < w 5 ∧
    w 5 < w 6 ∧
    w 1+w 6 ≠ w 2+w 4 ∧
    w 1+w 6 ≠ w 3+w 5 ∧
    w 0+w 6 ≠ w 2+w 5 ∧
    w 1+w 7 ≠ w 2+w 5 ∧
    w 1+w 5 ≠ w 3+w 4 ∧
    w 2+w 6 ≠ w 3+w 4 ∧
    w 0+w 4 ≠ w 1+w 2 ∧
    w 0+w 7 ≠ w 1+w 5 ∧
    w 0+w 7 ≠ w 2+w 6 ∧
    w 3+w 7 ≠ w 5+w 6 ∧
    w 0+w 7 ≠ w 2+w 4 ∧
    w 0+w 7 ≠ w 3+w 5 ∧
    w 1+w 5 ≠ w 2+w 3 ∧
    w 2+w 6 ≠ w 4+w 5 ∧
    w 0+w 5 ≠ w 2+w 4 ∧
    w 2+w 7 ≠ w 3+w 5 ∧
    w 0+w 6 ≠ w 3+w 4 ∧
    w 3+w 7 ≠ w 4+w 5

theorem checks {w : Fin 8 → ℤ} (a : Valid w) : passes w := by
  have bad (i j k l : Fin 8) (p : i < j) (q : k < l) (e : i ≠ k) :
      w i+w j ≠ w k+w l := fun b => e (a.2 i j k l p q b)
  exact ⟨
    bad 0 7 1 6 (by decide) (by decide) (by decide),
    bad 0 7 2 5 (by decide) (by decide) (by decide),
    bad 0 7 3 4 (by decide) (by decide) (by decide),
    bad 0 4 1 3 (by decide) (by decide) (by decide),
    bad 3 7 4 6 (by decide) (by decide) (by decide),
    bad 0 6 1 5 (by decide) (by decide) (by decide),
    bad 1 7 2 6 (by decide) (by decide) (by decide),
    bad 0 5 2 3 (by decide) (by decide) (by decide),
    bad 2 7 4 5 (by decide) (by decide) (by decide),
    bad 1 5 2 4 (by decide) (by decide) (by decide),
    bad 0 6 2 4 (by decide) (by decide) (by decide),
    bad 4 7 5 6 (by decide) (by decide) (by decide),
    bad 2 7 3 6 (by decide) (by decide) (by decide),
    bad 2 5 3 4 (by decide) (by decide) (by decide),
    bad 0 3 1 2 (by decide) (by decide) (by decide),
    bad 2 6 3 5 (by decide) (by decide) (by decide),
    bad 1 7 3 5 (by decide) (by decide) (by decide),
    bad 1 6 3 4 (by decide) (by decide) (by decide),
    bad 1 6 2 5 (by decide) (by decide) (by decide),
    bad 0 5 1 4 (by decide) (by decide) (by decide),
    a.1 1 2 (by decide),
    a.1 2 3 (by decide),
    a.1 4 5 (by decide),
    a.1 5 6 (by decide),
    bad 1 6 2 4 (by decide) (by decide) (by decide),
    bad 1 6 3 5 (by decide) (by decide) (by decide),
    bad 0 6 2 5 (by decide) (by decide) (by decide),
    bad 1 7 2 5 (by decide) (by decide) (by decide),
    bad 1 5 3 4 (by decide) (by decide) (by decide),
    bad 2 6 3 4 (by decide) (by decide) (by decide),
    bad 0 4 1 2 (by decide) (by decide) (by decide),
    bad 0 7 1 5 (by decide) (by decide) (by decide),
    bad 0 7 2 6 (by decide) (by decide) (by decide),
    bad 3 7 5 6 (by decide) (by decide) (by decide),
    bad 0 7 2 4 (by decide) (by decide) (by decide),
    bad 0 7 3 5 (by decide) (by decide) (by decide),
    bad 1 5 2 3 (by decide) (by decide) (by decide),
    bad 2 6 4 5 (by decide) (by decide) (by decide),
    bad 0 5 2 4 (by decide) (by decide) (by decide),
    bad 2 7 3 5 (by decide) (by decide) (by decide),
    bad 0 6 3 4 (by decide) (by decide) (by decide),
    bad 3 7 4 5 (by decide) (by decide) (by decide)⟩

end ClockNetwork.EightGrid
