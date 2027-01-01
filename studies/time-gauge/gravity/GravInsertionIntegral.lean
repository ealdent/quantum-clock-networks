import GravJoint

/-! # An integrated bound on the joint space from the two conditional Born laws -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

theorem integrate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z : Lp E 2 μ) (k : ℝ) (h : ∀ᵐ t ∂μ, ‖x t‖^2 ≤ k * (⟪y t,z t⟫_ℂ).re) :
    ‖x‖^2 ≤ k * (⟪y,z⟫_ℂ).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  change RCLike.re ⟪x,x⟫_ℂ ≤ k * RCLike.re ⟪y,z⟫_ℂ
  rw [L2.inner_def,L2.inner_def,← integral_re (L2.integrable_inner (𝕜:=ℂ) x x),
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) y z),← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner (𝕜:=ℂ) x x).re
    ((L2.integrable_inner (𝕜:=ℂ) y z).re.const_mul k) ?_
  filter_upwards [h] with t ht
  rwa [← InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]

theorem integrate_joint (x z : Space) (k : ℝ)
    (h : ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, ‖x t w‖^2 ≤ k * (z t w).re) :
    ‖x‖^2 ≤ k * (⟪J 1,z⟫_ℂ).re := by
  apply integrate
  rw [J_one]
  filter_upwards [h,tensor_ae (WJ 1) (WJ 1),WJ_ae 1] with t ht e d
  rw [e,d,eval_one,one_smul]
  apply integrate
  filter_upwards [ht,WJ_ae 1] with w hw he
  rw [he,eval_one,RCLike.inner_apply,map_one,mul_one]
  exact hw
#print axioms integrate
#print axioms integrate_joint
end ADM.Quantum.GravJoint.Local
