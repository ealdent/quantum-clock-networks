import GravJointSpace

/-! # Elementary tensors and explicit polynomial packets -/
noncomputable section
namespace ADM.Quantum.GravJoint
open MeasureTheory Set Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense poly_mem)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

/-- First argument is the scalar variance amplitude, second is gravitational. -/
def tensor (x y : Weighted) : Space :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).compLp x

theorem tensor_ae (x y : Weighted) :
    ⇑(tensor x y) =ᵐ[μ] fun t => x t • y :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coeFn_compLp x

theorem inner_tensor (x y u v : Weighted) :
    ⟪tensor x y,tensor u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [tensor_ae x y,tensor_ae u v] with t h k
  rw [h,k,inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

theorem norm_tensor (x y : Weighted) :
    ‖tensor x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  apply Complex.ofReal_injective
  rw [mul_pow,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  have h := inner_tensor x y x y
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact h

theorem J_monomial (n : ℕ) (f : ℂ[X]) :
    J (monomial n f) = tensor (WJ f) (WJ (X^n)) := by
  apply Lp.ext
  filter_upwards [J_ae (monomial n f),tensor_ae (WJ f) (WJ (X^n)),WJ_ae f] with t a b c
  rw [a,b,c,slice_monomial,map_smul]

theorem J_one : J 1 = tensor (WJ 1) (WJ 1) := by
  simpa only [monomial_one_right_eq_X_pow,pow_zero] using J_monomial 0 1

theorem J_unit : ‖J 1‖ = 1 := by
  have e : ‖WJ 1‖ = 1 := by
    rw [← HalfFock.Dilation.logChart.norm_map (WJ 1),
      HalfFock.Dilation.logChart_WJ,HalfFock.Dilation.J_unit]
  rw [J_one,norm_tensor,e,one_mul]

theorem slice_product (t : ℝ) (p q : ℂ[X]) :
    slice t (C p * q.map C) = p.eval (t:ℂ) • q := by
  have e : ((aeval (R:=ℂ) (t:ℂ)).toRingHom.comp (C : ℂ →+* ℂ[X])) = RingHom.id ℂ := by
    apply RingHom.ext
    intro c
    change aeval (t:ℂ) (C c) = c
    rw [aeval_C]
    rfl
  rw [map_mul,slice,coe_mapAlgHom,map_C,Polynomial.map_map]
  erw [e,Polynomial.map_id,C_mul']
  rfl

theorem J_product (p q : ℂ[X]) :
    J (C p * q.map C) = tensor (WJ p) (WJ q) := by
  apply Lp.ext
  filter_upwards [J_ae (C p * q.map C),tensor_ae (WJ p) (WJ q),WJ_ae p] with t a b c
  rw [a,b,c,slice_product,map_smul]

#print axioms tensor_ae
#print axioms inner_tensor
#print axioms norm_tensor
#print axioms J_monomial
#print axioms J_one
#print axioms J_unit
#print axioms J_product
end ADM.Quantum.GravJoint
