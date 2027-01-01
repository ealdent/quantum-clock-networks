import LapsePairSignal

/-! # The fixed-input energy estimate for two real lapses -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {d : Cap.Density Ω} {κ : ℝ}
def fixed (u : Study R (Torus.State μ F)) :=
  15*‖u.hit l P.w‖^2 + 262*(P.K*‖u.H l u.ψ‖^2) + 256*(P.K*‖u.H m u.ψ‖^2)

def mark (u : Study R (Torus.State μ F)) := P.K*‖u.ψ.val‖^2

theorem fixed_nn (u : Study R (Torus.State μ F)) : 0 ≤ fixed P u := by
  have hk := P.K_nn
  unfold fixed
  positivity

theorem mark_nn (u : Study R (Torus.State μ F)) : 0 ≤ mark P u :=
  mul_nonneg P.K_nn (sq_nonneg _)

/-- All terms except the signed spatial bracket sum involve only
three fixed inputs to the two normal generators and the initial norm. -/
theorem energy (h : One.Readout u A) (hc : Contact u d l κ) (hm : Matched l m u) (N : ℕ) :
    3 * (strength P d u.ψ.val κ * Band.harmonic N)^2 ≤
      (fixed P u + 8 * Band.fluxSum (P.probes u) N) * mark P u := by
  have hh : Band.Lower (P.probes u) N (strength P d u.ψ.val κ) :=
    fun n _ => (signal P h hc n).ge
  have he := Band.energy P.turn (pulled P u) (abs_nonneg _) (mark_nn P u)
    hh (local_pair P u hm (add_velocity h _)) (marks P h N)
    (primary_load P h N) (secondary_load P h N) le_rfl
  change 3 * _ ≤ (15 * Band.U (P.probes u) 0 + _ + _ + _) * _ at he
  rw [initial_energy P h] at he
  exact he
#print axioms fixed_nn
#print axioms mark_nn
#print axioms energy

end ADM.LapseShell.Dual
