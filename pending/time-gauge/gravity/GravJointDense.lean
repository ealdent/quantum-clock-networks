import GravJointTensor

/-! # Totality of the two-label monomials
Testing the inner coordinate against a countable family makes the exceptional
set common to all tests. The proof requires no choice of joint point values.
-/
noncomputable section
namespace ADM.Quantum.GravJoint
open MeasureTheory Set Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense poly_mem)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


theorem weighted_total (h : Weighted) (h0 : ∀ n : ℕ, ⟪h,WJ (X^n)⟫_ℂ = 0) : h = 0 := by
  apply HalfFock.Dilation.logChart.injective
  rw [map_zero]
  apply HalfFock.Dilation.powers_total 0
  intro n
  rw [← HalfFock.Dilation.logChart_WJ,HalfFock.Dilation.logChart.inner_map_map,h0]

/-- Contract the θ coordinate against a fixed amplitude. -/
def component (y : Weighted) (v : Space) : Weighted :=
  (innerSL ℂ y).compLp v

theorem component_ae (y : Weighted) (v : Space) :
    ⇑(component y v) =ᵐ[μ] fun t => ⟪y,v t⟫_ℂ :=
  (innerSL ℂ y).coeFn_compLp v

theorem component_inner (y : Weighted) (v : Space) (x : Weighted) :
    ⟪component y v,x⟫_ℂ = ⟪v,tensor x y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [component_ae y v,tensor_ae x y] with t h k
  rw [h,k,inner_smul_right,RCLike.inner_apply,inner_conj_symm]

theorem monomials_total (v : Space)
    (h0 : ∀ m n : ℕ, ⟪v,J (monomial n (X^m))⟫_ℂ = 0) : v = 0 := by
  have hz (n : ℕ) : component (WJ (X^n)) v = 0 := by
    apply weighted_total
    intro m
    rw [component_inner,← J_monomial,h0]
  have htz : ∀ᵐ t ∂μ, ∀ n : ℕ, ⟪v t,WJ (X^n)⟫_ℂ = 0 := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [component_ae (WJ (X^n)) v,Lp.coeFn_zero ℂ 2 μ] with t h k
    rw [hz,k] at h
    rw [← inner_conj_symm,← h]
    exact map_zero _
  apply Lp.ext
  filter_upwards [htz,Lp.coeFn_zero Weighted 2 μ] with t h k
  exact (weighted_total (v t) h).trans k.symm

theorem J_dense : DenseRange J := by
  let K := LinearMap.range J
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    exact monomials_total y (fun m n =>
      (K.mem_orthogonal' y).mp hy _ ⟨monomial n (X^m),rfl⟩)
  intro x
  change x ∈ closure (K : Set Space)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,he,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

#print axioms weighted_total
#print axioms component_inner
#print axioms monomials_total
#print axioms J_dense
end ADM.Quantum.GravJoint
