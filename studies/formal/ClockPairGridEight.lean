import Formal.ClockPairGridCriterion

/-!
An eight-level pattern from the bounded search. Check its endpoints, maximum displacement and the complete list of ordered index comparisons in the kernel.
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


def eight : Fin 8 → ℤ := ![0,-2,-1,-1,-1,2,1,0]

theorem ends : Ends eight := by
  unfold Ends
  decide +kernel

theorem fits : Fits eight 2 := by
  unfold Fits
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem unique : Distinct eight := by
  unfold Distinct
  decide +kernel

theorem upper : Feasible 8 2 2 :=
  (test (by decide : 2 < 8)).mpr ⟨eight,ends,fits,unique⟩

end ClockNetwork.PairGrid
