import SliceOrbitNoiseProduct

/-! # One-sided state-dependent calibration -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}
open ContinuousLinearMap Leak
open scoped InnerProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A B : Pair.Op F} (J : ↥neutral →ₗᵢ[ℂ] F)

theorem mismatch_state (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hc : Commute A B) {Y : End} (hY : IsSelfAdjoint Y) (v : ↥neutral) :
    ‖⟪v,(Y*compress J B-compress J B*Y) v⟫_ℂ‖ ≤
      2 * ‖mismatch J A Y v‖ * ‖B (J v)‖ := by
  rw [initial_eq J hA hY hc,sub_apply,comp_apply,comp_apply,comp_apply,comp_apply,inner_sub_right,
    adjoint_inner_right,adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap,
    ← adjoint_inner_left B,hB.adjoint_eq]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans_eq (by ring))

theorem center_state (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hc : Commute A B) {Y : End} (hY : IsSelfAdjoint Y) (v : ↥neutral) (b : ℝ) :
    ‖⟪v,(Y*compress J B-compress J B*Y) v⟫_ℂ‖ ≤
      2 * ‖mismatch J A Y v‖ * ‖B (J v) - (b:ℂ) • J v‖ := by
  have hi : compress J 1 = 1 := by
    change (J.toContinuousLinearMap†) ∘L ((1:Pair.Op F) ∘L J.toContinuousLinearMap) = 1
    exact J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map
  have hbs : IsSelfAdjoint ((b:ℂ) • (1:Pair.Op F)) := by
    simp [IsSelfAdjoint,star_smul]
  have hv := mismatch_state J hA (hB.sub hbs)
    (hc.sub_right ((Commute.one_right A).smul_right _)) hY v
  have hz : Y * ((b:ℂ) • (1:End)) = ((b:ℂ) • (1:End)) * Y := by
    ext x
    simp only [mul_apply,smul_apply,one_apply,map_smul]
  rw [map_sub,map_smul,hi,mul_sub,sub_mul,hz,sub_sub_sub_cancel_right] at hv
  exact hv

#print axioms mismatch_state
#print axioms center_state

end Kick

end ADM.Slice
