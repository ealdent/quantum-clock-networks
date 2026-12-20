import Formal.ClockEightGridBuild

/-!
Two explicit sets of offsets suffice. Check the coarse cases directly and use separation by index sum beyond them.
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


def coarse : Fin 8 → ℤ := ![0,-3,-2,0,-2,1,0,0]

theorem ends : Ends coarse := by
  unfold Ends
  decide +kernel

theorem fits : Fits coarse 3 := by
  unfold Fits
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem first : Valid (label 4 coarse) := by
  unfold Valid
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem rest : ∀ j : Fin 4, Valid (label (5+j.val) PairGrid.eight) := by
  unfold Valid
  decide +kernel

theorem four (t : 3 < (4:ℝ)*η) : Supports 8 2 η 4 :=
  build (by decide) (by decide) fits ends first (by simpa using t)

theorem higher (p : 5 ≤ D) (t : 2 < (D:ℝ)*η) : Supports 8 2 η D := by
  by_cases u : 4*2 < D
  · exact GridRadius.sufficient (by decide) (by decide) PairGrid.upper (by omega) (by simpa using t)
  have b : Valid (label D PairGrid.eight) := by
    have e := rest ⟨D-5,by omega⟩
    simpa only [show 5+(D-5) = D by omega] using e
  exact build (by decide) (by omega) PairGrid.fits PairGrid.ends b (by simpa using t)

end ClockNetwork.EightGrid
