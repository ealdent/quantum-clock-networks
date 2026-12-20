import Formal.ClockEightGridChecks

/-!
Exhaust the five choices per interior energy. The kernel evaluates all six finite quantifiers without a native-code oracle.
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


def small (a b c d e f : Fin 5) : Fin 8 → ℤ :=
  ![0,(a.val+2:ℕ),(b.val+6:ℕ),(c.val+10:ℕ),(d.val+14:ℕ),(e.val+18:ℕ),(f.val+22:ℕ),28]

set_option maxHeartbeats 5000000 in
theorem obstruction : ∀ a b c d e f, ¬ passes (small a b c d e f) := by
  unfold passes
  decide +kernel

end ClockNetwork.EightGrid
