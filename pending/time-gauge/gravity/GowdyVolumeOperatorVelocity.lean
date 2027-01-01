import GowdyVolumeOperatorCore

/-! # Exact strong domain after an isometric change of representation

Let J(c) be any family of isometries whose velocity on the momentum
graph is α J(c)K, for a nonzero imaginary α. Differentiating preserved
inner products identifies every possible velocity. Surjectivity of J(c)
is unnecessary, even when testing an arbitrary target vector.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x y z w : Kin E}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : ℝ → Kin E →ₗᵢ[ℂ] F) (c : ℝ) {α : ℂ}

private theorem constant_pair {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (V : ℝ → X →ₗᵢ[ℂ] Y)
    {s : ℝ} {p q : X} {a b : Y}
    (hp : HasDerivAt (fun r => V r p) a s) (hq : HasDerivAt (fun r => V r q) b s) :
    ⟪V s p,b⟫_ℂ + ⟪a,V s q⟫_ℂ = 0 := by
  have h := hp.inner ℂ hq
  have he : (fun r => ⟪V r p,V r q⟫_ℂ) = fun _ => ⟪p,q⟫_ℂ :=
    funext fun r => (V r).inner_map_map p q
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

theorem velocity_iff (ha : α ≠ 0) (hs : conj α = -α)
    (hJ : ∀ u v : Kin E, TimesK u v → HasDerivAt (fun t => J t u) (α • J c v) c) :
    TimesK x w ↔ HasDerivAt (fun t => J t x) (α • J c w) c := by
  refine ⟨hJ x w,fun hx => test_iff.mpr ?_⟩
  intro u v hv
  have ht := constant_pair J (hJ u v hv) hx
  rw [inner_smul_right,inner_smul_left,hs,neg_mul,← sub_eq_add_neg,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map] at ht
  exact (mul_left_cancel₀ ha (sub_eq_zero.mp ht)).symm

variable [CompleteSpace E] [CompleteSpace F]

theorem velocity_graph_iff (ha : α ≠ 0) (hs : conj α = -α)
    (hJ : ∀ u v : Kin E, TimesK u v → HasDerivAt (fun t => J t u) (α • J c v) c)
    {y : F} : HasDerivAt (fun t => J t x) y c ↔
      ∃ w : Kin E, TimesK x w ∧ y = α • J c w := by
  constructor
  · intro hx
    let L := (J c).toContinuousLinearMap
    let w := α⁻¹ • ContinuousLinearMap.adjoint L y
    have hw : TimesK x w := by
      apply test_iff.mpr
      intro u v hv
      have ht := constant_pair J (hJ u v hv) hx
      rw [inner_smul_left,hs,neg_mul,← sub_eq_add_neg,LinearIsometry.inner_map_map] at ht
      apply mul_left_cancel₀ ha
      rw [← sub_eq_zero.mp ht]
      unfold w
      rw [inner_smul_right,mul_inv_cancel_left₀ ha,ContinuousLinearMap.adjoint_inner_right]
      rfl
    exact ⟨w,hw,hx.unique (hJ x w hw)⟩
  rintro ⟨w,hw,rfl⟩
  exact hJ x w hw

theorem differentiable_iff (ha : α ≠ 0) (hs : conj α = -α)
    (hJ : ∀ u v : Kin E, TimesK u v → HasDerivAt (fun t => J t u) (α • J c v) c) :
    DifferentiableAt ℝ (fun t => J t x) c ↔ x ∈ (K E).domain := by
  rw [domain_iff]
  constructor
  · intro hx
    obtain ⟨w,hw,_⟩ := (velocity_graph_iff J c ha hs hJ).mp hx.hasDerivAt
    exact ⟨w,hw⟩
  rintro ⟨w,hw⟩
  exact (hJ x w hw).differentiableAt

#print axioms velocity_iff
#print axioms velocity_graph_iff
#print axioms differentiable_iff

end ADM.Gowdy.VolumeOperator
