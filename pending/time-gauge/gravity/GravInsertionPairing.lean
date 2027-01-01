import GravInsertionIntegral

/-! # Integrating identities and positive bounds for joint packets -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

theorem pair_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y a b c d : Lp E 2 μ) (z w : ℂ)
    (h : ∀ᵐ t ∂μ, ⟪x t,y t⟫_ℂ = z * ⟪a t,b t⟫_ℂ + w * ⟪c t,d t⟫_ℂ) :
    ⟪x,y⟫_ℂ = z * ⟪a,b⟫_ℂ + w * ⟪c,d⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_const_mul,← integral_const_mul,
    ← integral_add ((L2.integrable_inner (𝕜:=ℂ) a b).const_mul z)
      ((L2.integrable_inner (𝕜:=ℂ) c d).const_mul w)]
  exact integral_congr_ae h

theorem joint_integral (x y a b c d : Space) (z w : ℂ)
    (h : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, conj (x t s) * y t s =
       z * (conj (a t s) * b t s) + w * (conj (c t s) * d t s)) :
    ⟪x,y⟫_ℂ = z * ⟪a,b⟫_ℂ + w * ⟪c,d⟫_ℂ := by
  apply pair_integral
  filter_upwards [h] with t ht
  apply pair_integral
  filter_upwards [ht] with s hs
  rw [RCLike.inner_apply,RCLike.inner_apply,RCLike.inner_apply,
    mul_comm (y t s),mul_comm (b t s),mul_comm (d t s)]
  exact hs

theorem joint_bound (x y z : Space) (k : ℝ)
    (h : ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, ‖x t w‖^2 ≤ k * ((y t w).re * (z t w).re) ∧
      (y t w).im = 0) :
    ‖x‖^2 ≤ k * (⟪y,z⟫_ℂ).re := by
  apply integrate
  filter_upwards [h] with t ht
  apply integrate
  filter_upwards [ht] with w hw
  rw [RCLike.inner_apply,mul_comm (z t w),Complex.mul_re,Complex.conj_re,Complex.conj_im,hw.2,
    neg_zero,zero_mul,sub_zero]
  exact hw.1
#print axioms pair_integral
#print axioms joint_integral
#print axioms joint_bound
end ADM.Quantum.GravJoint.Local
