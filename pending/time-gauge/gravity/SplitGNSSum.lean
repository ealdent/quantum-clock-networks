import SplitGNSTranslate

/-! # Finite superpositions of ordered histories -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- A history with total lapse h acts as T h on the zero copy. -/
theorem path_dilation (p q : List (R × ℝ)) (x y : Space) :
    Tendsto (fun j => ⟪pathOp p j x,pathOp q j y⟫_ℂ) atTop
      (𝓝 ⟪T (effective p) (η 0 x),T (effective q) (η 0 y)⟫_ℂ) := by
  rw [T_η,T_η,add_zero,add_zero,inner_η]
  exact path_overlap p q x y

/-- Compressing back onto the initial copy gives precisely the Gaussian multiplier. -/
theorem compression (h f : R) (x : Space) :
    (η f).toContinuousLinearMap.adjoint (T h (η f x)) =
      (Real.exp (-variance h / 2) : ℂ) • x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,inner_smul_right,T_η]
  change ⟪η f y,η (h+f) x⟫_ℂ = _
  rw [inner_η,add_sub_cancel_right]

variable {ι κ : Type*}

/-- Any two fixed finite superpositions, with arbitrary complex coefficients
and history-dependent input vectors, have the indicated limiting overlap. -/
theorem sum_overlap (s : Finset ι) (r : Finset κ) (p : ι → List (R × ℝ))
    (q : κ → List (R × ℝ)) (a : ι → ℂ) (b : κ → ℂ) (x : ι → Space) (y : κ → Space) :
    Tendsto (fun j => ⟪∑ i ∈ s, a i • pathOp (p i) j (x i),
        ∑ k ∈ r, b k • pathOp (q k) j (y k)⟫_ℂ) atTop
      (𝓝 ⟪∑ i ∈ s, a i • η (effective (p i)) (x i),
        ∑ k ∈ r, b k • η (effective (q k)) (y k)⟫_ℂ) := by
  simp only [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,inner_η]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro k _
  exact ((path_overlap (p i) (q k) (x i) (y k)).const_mul (conj (a i))).const_mul (b k)

/-- Applying fixed further operations to the two superpositions induces
unitary translations on the two limiting vectors. -/
theorem sum_translated (v w : List (R × ℝ)) (s : Finset ι) (r : Finset κ)
    (p : ι → List (R × ℝ)) (q : κ → List (R × ℝ)) (a : ι → ℂ) (b : κ → ℂ)
    (x : ι → Space) (y : κ → Space) :
    Tendsto (fun j => ⟪pathOp v j (∑ i ∈ s, a i • pathOp (p i) j (x i)),
        pathOp w j (∑ k ∈ r, b k • pathOp (q k) j (y k))⟫_ℂ) atTop
      (𝓝 ⟪T (effective v) (∑ i ∈ s, a i • η (effective (p i)) (x i)),
        T (effective w) (∑ k ∈ r, b k • η (effective (q k)) (y k))⟫_ℂ) := by
  simpa only [map_sum,map_smul,path_append,ContinuousLinearMap.mul_apply,effective_append,T_η]
    using sum_overlap s r (fun i => v ++ p i) (fun k => w ++ q k) a b x y

theorem sum_norm (s : Finset ι) (p : ι → List (R × ℝ)) (a : ι → ℂ) (x : ι → Space) :
    Tendsto (fun j => ‖∑ i ∈ s, a i • pathOp (p i) j (x i)‖) atTop
      (𝓝 ‖∑ i ∈ s, a i • η (effective (p i)) (x i)‖) := by
  have h := (Complex.continuous_re.tendsto _).comp (sum_overlap s s p p a a x x)
  simpa only [Function.comp_def,←RCLike.re_to_complex,
    ←InnerProductSpace.norm_sq_eq_re_inner,Real.sqrt_sq (norm_nonneg _)] using h.sqrt

#print axioms path_dilation
#print axioms compression
#print axioms sum_overlap
#print axioms sum_translated
#print axioms sum_norm
end ADM.Split.Finite.GNS
