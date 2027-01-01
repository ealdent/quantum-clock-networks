import SliceFormBase

/-! # Entering the true generator domain from the speed of one vector -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000

open Slice Slice.GroupLaw
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Slice.Pair.Op E} {C : ℝ} {v : E}

/-- A Lipschitz orbit bound transfers to the weak adjoint test, without any
differentiability assumption on the moving state itself. -/
theorem adjoint_estimate (hu : GroupLaw U)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖U t v-v‖ ≤ C * |t|) (u : ↥(domain U)) :
    ‖⟪v,energy U u⟫_ℂ‖ ≤ C * ‖u‖ := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖U (-t) v-v‖ ≤ C * |t| := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg
    simpa only [abs_neg] using hn.eventually h
  have he : Tendsto (fun t : ℝ => t⁻¹ • (U t u.val - u.val))
      (𝓝[≠] 0) (𝓝 (velocity U u)) := by
    simpa only [zero_add,hu.zero,ContinuousLinearMap.one_apply] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (domain_deriv u))
  rw [energy_eq,inner_smul_right,norm_mul,Complex.norm_I,one_mul]
  apply le_of_tendsto ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) he).norm
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t hh hne
  have hn : t ≠ 0 := hne
  rw [← Complex.coe_smul,inner_smul_right,inner_sub_right,← hu.reverse_inner,← inner_sub_left,
    norm_mul,Complex.norm_real,norm_inv,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
    (inv_nonneg.mpr (abs_nonneg t))).trans ?_
  rw [inv_mul_le_iff₀ (abs_pos.mpr hn)]
  calc
    _ ≤ (C * |t|) * ‖u.val‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = _ := by rw [mul_comm C,mul_assoc]; rfl

/-- Proof by maximality of the actual generator. In particular a bound on an
orbit suffices even in the absence of a differentiated likelihood formula. -/
theorem in_domain [CompleteSpace E] (hu : GroupLaw U) (hC : 0 ≤ C)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖U t v-v‖ ≤ C * |t|) :
    ∃ u : ↥(domain U), u.val = v ∧ ‖energy U u‖ ≤ C := by
  let L : ↥(domain U) →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp (energy U)
  have hL (x : ↥(domain U)) : ‖L x‖ ≤ C * ‖x‖ := adjoint_estimate hu h x
  obtain ⟨g,hg,he⟩ := exists_extension_norm_eq (domain U) (L.mkContinuous C hL)
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective g
  have hw : ‖w‖ ≤ C := by
    rw [← (InnerProductSpace.toDual ℂ E).norm_map w,he]
    exact L.mkContinuous_norm_le hC hL
  have hsym (x : ↥(domain U)) : ⟪energy U x,v⟫_ℂ = ⟪x.val,w⟫_ℂ := by
    have ht : ⟪w,x.val⟫_ℂ = ⟪v,energy U x⟫_ℂ := hg x
    rw [← inner_conj_symm,← ht,inner_conj_symm]
  obtain ⟨u,hu',he'⟩ := hu.maximal hu.domain_dense v w hsym
  exact ⟨u,hu',he' ▸ hw⟩

#print axioms adjoint_estimate
#print axioms in_domain
end ADM.MovingGauge
