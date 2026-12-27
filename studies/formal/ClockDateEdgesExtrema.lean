import Formal.ClockDateEdgesRange

/-!
The greatest lower bound at any prescribed overlap, and the least upper bound through unit overlap. No fixed dimension or degeneracy assumptions enter the optimization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

open Filter Topology

theorem attain_limit (a : -1 ≤ x) (e : x^2 = η^2) :
    ∀ᶠ n in atTop, result n x ∈ possible η := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop x)] with n p b
  exact example_mem p a b e

theorem lower_edge (p : 0 ≤ η) :
    IsGLB (possible η) (η^2 / DateRisk.denom η) := by
  refine ⟨fun _ h => (limits p h).1,?_⟩
  intro b hb
  apply ge_of_tendsto (result_limit η)
  exact (attain_limit (show -1 ≤ η by linarith) (η:=η) rfl).mono fun _ h => hb h

theorem upper_edge (p : 0 ≤ η) (t : η ≤ 1) :
    IsLUB (possible η) (η^2 / DateRisk.denom (-η)) := by
  refine ⟨fun _ h => (limits p h).2,?_⟩
  intro b hb
  have e := result_limit (-η)
  rw [neg_sq] at e
  apply le_of_tendsto e
  exact (attain_limit (show -1 ≤ -η by linarith) (neg_sq η)).mono fun _ h => hb h

end ClockNetwork.DateEdges
