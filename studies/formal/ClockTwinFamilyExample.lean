import Formal.ClockTwinFamilyResult

/-!
A qubit with two mirror populations has no uniform single-clock direction test. A shared choice can be compared optimally, and six readings are minimal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinFamily
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}
open TwinMinimum (Query rate)
open OddTrial (limits)
open GridLaw (Safe dates)
open RayFrame (Normal)
variable {A : Type} {f : A → X → ℂ} {s₀ : ℝ}
variable {W R : Mat (X × X)}

open OddFlip (clock qubit)

def source (p : ℝ) (b : Bool) := if b then qubit p else qubit (1-p)

theorem example_qubits {p : ℝ} (a : 0 < p) (b : p < 1) (z : p ≠ 1/2) :
    Normal (source p) ∧ ¬ OddPath.Contrast clock (source p) ∧
      ∀ n, Possible clock (source p) n ↔ 6 ≤ n := by
  have d := sub_pos.mpr b
  have w := sub_lt_self 1 a
  have e : Normal (source p) := by
    intro i
    cases i
    · exact OddFlip.ready d.le w.le
    exact OddFlip.ready a.le b.le
  have h : Clear clock (source p) := by
    rw [finite]
    intro i
    cases i
    · exact OddFlip.asymmetric d w (by intro u;apply z;linarith)
    exact OddFlip.asymmetric a b z
  have g (i : Bool) : source p i ∈ limits (source p) :=
    subset_closure (Set.mem_range_self _)
  have j : OddFlip.Opposite clock (source p true) (source p false) :=
    OddFlip.reflects a.le b.le
  refine ⟨e,((separation clock e).mpr ⟨h,_,g true,_,g false,j⟩).2,fun m => ?_⟩
  rw [classification clock e,and_iff_left h]

end ClockNetwork.TwinFamily
