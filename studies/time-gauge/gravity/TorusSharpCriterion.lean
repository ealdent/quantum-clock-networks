import TorusSharpCriterionGraph

/-! # The domain is exactly where the decoder sequence stays bounded -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {L : Op D} {b : ℝ} {S : ℕ → ↥neutral →L[ℂ] ↥neutral}
  {x y : ↥neutral}

/-- Represent the bounded weak derivative on the dense core, then use
maximality to put the representing vector on the closed graph. -/
theorem domain_of_weak_bound (hb : b ≠ 0) (hm : Maximal L) {C : ℝ}
    (h : ∀ z : D, ‖⟪x,(b:ℂ) • j (L z)⟫_ℂ‖ ≤ C * ‖j z‖) :
    ∃ y : ↥neutral, (x,y) ∈ graph L := by
  let K := LinearMap.range j
  let e := LinearEquiv.ofInjective j j_injective
  let f : D →ₗ[ℂ] ℂ := (innerSL ℂ x).toLinearMap.comp ((b:ℂ) • (j.comp L))
  let g : K →L[ℂ] ℂ := (f.comp e.symm.toLinearMap).mkContinuous C (by
    intro v
    obtain ⟨z,rfl⟩ := e.surjective v
    change ‖f (e.symm (e z))‖ ≤ C * ‖j z‖
    rw [LinearEquiv.symm_apply_apply]
    exact h z)
  have hd : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (j_dense w)
    rintro _ ⟨z,rfl⟩
    exact ⟨e z,rfl⟩
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℂ ↥neutral).surjective
    (g.extend K.subtypeL hd K.subtypeₗᵢ.isometry.isUniformInducing)
  have he (z : D) : ⟪y,j z⟫_ℂ = ⟪x,(b:ℂ) • j (L z)⟫_ℂ := by
    have hz := DFunLike.congr_fun hy (K.subtypeL (e z))
    rw [ContinuousLinearMap.extend_eq] at hz
    change ⟪y,j z⟫_ℂ = f (e.symm (e z)) at hz
    rw [LinearEquiv.symm_apply_apply] at hz
    exact hz
  refine ⟨(b:ℂ)⁻¹ • y,hm _ _ fun z => ?_⟩
  have hw : ⟪j z,y⟫_ℂ = ⟪(b:ℂ) • j (L z),x⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg conj (he z)
  rw [inner_smul_right,hw,inner_smul_left,Complex.conj_ofReal,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hb)]

/-- Outside the graph domain every sufficiently late norm exceeds each
prescribed threshold. This direction needs no comparison between indices. -/
theorem norm_atTop_of_not_domain
    (hb : b ≠ 0) (hm : Maximal L) (hS : ∀ n, IsSelfAdjoint (S n))
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (hout : ¬ ∃ y : ↥neutral, (x,y) ∈ graph L) :
    Tendsto (fun n => ‖S n x‖) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have h : ¬ ∀ z : D, ‖⟪x,(b:ℂ) • j (L z)⟫_ℂ‖ ≤ C * ‖j z‖ :=
    fun h => hout (domain_of_weak_bound hb hm h)
  push Not at h
  obtain ⟨z,hz⟩ := h
  have ht := ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (hc z)).norm
  filter_upwards [ht.eventually (lt_mem_nhds hz)] with n hn
  have hs : ⟪S n x,j z⟫_ℂ = ⟪x,S n (j z)⟫_ℂ := (hS n).isSymmetric _ _
  change C * ‖j z‖ < ‖⟪x,S n (j z)⟫_ℂ‖ at hn
  rw [← hs] at hn
  by_contra! hh
  exact hn.not_ge ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)))

theorem domain_iff_bounded
    (hb : b ≠ 0) (hm : Maximal L) (hS : ∀ n, IsSelfAdjoint (S n))
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (hcomp : ∀ n m, n ≤ m → ∀ v, ‖S n v‖^2 ≤ 2 * (‖S m v‖^2 + ‖v‖^2))
    (x : ↥neutral) :
    (∃ y : ↥neutral, (x,y) ∈ graph L) ↔ ∃ C : ℝ, ∀ n, ‖S n x‖ ≤ C := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨Real.sqrt (2 * (‖(b:ℂ) • y‖^2 + ‖x‖^2)),fun n => ?_⟩
    exact Real.le_sqrt_of_sq_le (uniform_graph_bound hc hcomp hy n)
  · rintro ⟨C,hC⟩
    by_contra hout
    obtain ⟨n,hn⟩ := ((norm_atTop_of_not_domain hb hm hS hc hout).eventually
      (eventually_gt_atTop C)).exists
    exact hn.not_ge (hC n)

#print axioms domain_of_weak_bound
#print axioms norm_atTop_of_not_domain
#print axioms domain_iff_bounded

end ADM.Quantum.Sharp.Free
