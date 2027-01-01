import GowdyVolumeLocalBase
import GowdyVolumePrimitive

/-! # Local Green identity for the two-component graph

The terms containing the self-adjoint P cancel. The remaining
mixed terms are exactly the contribution of the second components
of the two pairings. -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)

theorem green (b : ℝ) (X Y U V : Fibre E F)
    (hY : Y.ofLp.2 = (Real.sqrt α : ℂ)⁻¹ • G.B b X.ofLp.1)
    (hV : V.ofLp.2 = (Real.sqrt α : ℂ)⁻¹ • G.B b U.ofLp.1) :
    ⟪rate G b X Y,U.ofLp.1⟫_ℂ + ⟪X.ofLp.1,rate G b U V⟫_ℂ =
      Complex.I*(α : ℂ) * (⟪X,V⟫_ℂ - ⟪Y,U⟫_ℂ) := by
  have h₀ : (Real.sqrt α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr α_pos).ne'
  have h₁ : G.B b X.ofLp.1 = (Real.sqrt α : ℂ) • Y.ofLp.2 := by
    rw [hY,smul_inv_smul₀ h₀]
  have h₂ : G.B b U.ofLp.1 = (Real.sqrt α : ℂ) • V.ofLp.2 := by
    rw [hV,smul_inv_smul₀ h₀]
  have h₃ : ⟪A.P b X.ofLp.1,U.ofLp.1⟫_ℂ = ⟪X.ofLp.1,A.P b U.ofLp.1⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.P_sa b) _ _
  have h₄ : (Real.sqrt α : ℂ)^2 = (α : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt α_pos.le]
  simp only [rate,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,
    h₁,h₂,h₃,WithLp.prod_inner_apply,map_neg,map_mul,Complex.conj_I,Complex.conj_ofReal]
  linear_combination
    (Complex.I * (⟪X.ofLp.2,V.ofLp.2⟫_ℂ - ⟪Y.ofLp.2,U.ofLp.2⟫_ℂ)) * h₄

#print axioms green

end ADM.Gowdy.VolumeLocal
