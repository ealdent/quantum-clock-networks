import SliceBlockLimitSign
import TorusSharpSpectator
import TorusMotionFlowReadout

/-! # No kernel on any spectator sector of the physical Hilbert space -/
noncomputable section
namespace ADM.Slice.Block.Limit
open Quantum Quantum.Sharp MeasureTheory Filter
open scoped InnerProduct InnerProductSpace Real Topology
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
open AntiWick (basis_left)
open AntiWick.Infinite (neutral momentum AllMode)
open Motion.Readout (meter detector)
open Sharp.Free (Occ spectator spectator_number spectator_real j e j_e)
open ContinuousLinearMap

private theorem sector_kernel {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} {u : F} (Y : E →ₗᵢ[ℂ] F)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hi : Function.Injective A)
    (he : ∀ v, B (Y v) = Y (A v)) (hu : B u = 0) :
    (Y.toContinuousLinearMap†) u = 0 := by
  apply hi
  rw [map_zero]
  apply ext_inner_left ℂ
  intro v
  rw [← adjoint_inner_left,ha.adjoint_eq,adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap,
    ← he,← adjoint_inner_right B,hb.adjoint_eq,hu,inner_zero_right,inner_zero_right]

theorem meter_kernel {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (ρ : TorusQuantum.Width) (i : Fin 5) (u : ↥neutral) (hu : meter a ρ i h u = 0) :
    u = 0 := by
  let k := a⁻¹ * (Real.sqrt 2 / ρ.val) * Real.sqrt h
  have hk : 0 < k := by have hρ := ρ.property; unfold k; positivity
  let A := quant (clipped_continuous 1 k) (clipped_le zero_lt_one k)
  have ha' : IsSelfAdjoint A := AntiWick.operator_selfAdjoint _ _ _
  have he (z : AllMode → ℂ) :
      ((detector a ρ i).dilate (Real.sqrt h)).value z = clipped 1 k (z (.inl i)).re := by
    change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ)
      ((Real.sqrt h • z) (.inl i))) = TorusAtlas.Clip.single 1 _
    simp only [Osgood.shearX,ContinuousLinearMap.smul_apply,Complex.reCLM_apply,
      Pi.smul_apply,Complex.smul_re,smul_eq_mul,k]
    congr 1
    ring
  have hy (ν : Occ) : ((spectator i ν).toContinuousLinearMap†) u = 0 :=
    sector_kernel _ ha' (Motion.Readout.hermitian _ _ _ _) (quant_injective zero_lt_one hk)
      (spectator_real i ν (clipped_continuous 1 k) (clipped_le zero_lt_one k) _ he) hu
  apply Subtype.ext
  apply lp.ext
  funext μ
  change u.val μ = 0
  by_cases h : momentum μ = 0
  · let ν : Occ := ⟨μ,h⟩
    have hz : ⟪j (e ν),u⟫_ℂ = 0 := by
      rw [← spectator_number i ν,← LinearIsometry.coe_toContinuousLinearMap,
        ← adjoint_inner_right,hy,inner_zero_right]
    rw [j_e] at hz
    exact (basis_left μ u.val).symm.trans hz
  · exact u.property μ h

theorem meter_injective {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (ρ : TorusQuantum.Width) (i : Fin 5) : Function.Injective (meter a ρ i h) := by
  intro v w he
  exact sub_eq_zero.mp (meter_kernel ha hh ρ i _ (by rw [map_sub,he,sub_self]))

#print axioms meter_kernel
#print axioms meter_injective
end ADM.Slice.Block.Limit
