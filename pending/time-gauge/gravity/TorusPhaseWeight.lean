import TorusPhaseProduct

/-! # Cofinite decay of the common Einstein input envelope -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

open LatticeAtlas (budget budget_sum)
open LatticeCharge (idx)
open TensorForm (Index K K_ge_one)

theorem envelope_small (i : Index) : envelope i ≤ budget i := by
  have hm : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : envelope i ≤ Real.exp (1 - K i) :=
    Real.exp_le_exp.mpr (by linarith)
  have h : 1 ≤ 2*K i^2 := by nlinarith [K_ge_one i]
  exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le h)

theorem site_limit :
    Tendsto (fun i : Site => envelope (idx i 0)) cofinite (𝓝 0) := by
  have hi : Function.Injective (fun i : Site => idx i 0) :=
    fun i k h => congrArg LatticeAtlas.site h
  exact (Summable.of_nonneg_of_le (fun _ => (LatticeAtlas.envelope_pos _).le)
    (fun i => envelope_small (idx i 0)) (budget_sum.comp_injective hi)).tendsto_cofinite_zero

#print axioms site_limit

end ADM.Quantum.TorusPhase
