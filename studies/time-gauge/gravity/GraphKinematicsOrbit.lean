import GraphKinematicsInfinitesimal

/-! # Spatial commutators require only first-order vector domains -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem orbit_eq (U V : E ≃ₗᵢ[ℂ] E) (x y : E) (t : ℝ) :
    ⟪t⁻¹ • (U.symm x - x), t⁻¹ • (V y - y)⟫_ℂ -
      ⟪t⁻¹ • (V.symm x - x), t⁻¹ • (U y - y)⟫_ℂ =
    ⟪U.symm (V.symm x), (t^2)⁻¹ • (U.symm (V.symm (U (V y))) - y)⟫_ℂ := by
  have ha : ⟪U.symm x - x,V y - y⟫_ℂ - ⟪V.symm x - x,U y - y⟫_ℂ =
      ⟪U.symm (V.symm x), U.symm (V.symm (U (V y))) - y⟫_ℂ := by
    simp only [inner_sub_left,inner_sub_right,U.symm.inner_map_map,V.symm.inner_map_map]
    simp only [U.symm.inner_map_eq_flip,V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
    abel
  simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_sub,ha,pow_two,mul_inv,Complex.ofReal_mul,mul_assoc]

/-- The limit on the group commutator is evaluated on y alone.
Neither mixed product of infinitesimal generators need be defined. -/
theorem orbit
    {U V : ℝ → E ≃ₗᵢ[ℂ] E} (hu : ∀ x, U 0 x = x) (hv : ∀ x, V 0 x = x)
    {x y X X' Y Y' Z : E}
    (hx : HasDerivAt (fun t => (U t).symm x) (-X) 0)
    (hx' : HasDerivAt (fun t => (V t).symm x) (-X') 0)
    (hy : HasDerivAt (fun t => U t y) Y 0)
    (hy' : HasDerivAt (fun t => V t y) Y' 0)
    (hz : Tendsto (fun t => (t^2)⁻¹ • ((U t).symm ((V t).symm (U t (V t y))) - y))
      (𝓝[≠] (0:ℝ)) (𝓝 Z)) :
    -⟪X,Y'⟫_ℂ + ⟪X',Y⟫_ℂ = ⟪x,Z⟫_ℂ := by
  have h₁ : (U 0).symm x = x := (U 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hu])
  have h₂ : (V 0).symm x = x := (V 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hv])
  have h₃ : Tendsto (fun t => (U t).symm ((V t).symm x)) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    have hs := hx.continuousAt.tendsto
    have ht := hx'.continuousAt.tendsto
    rw [h₁] at hs
    rw [h₂] at ht
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    rw [tendsto_iff_dist_tendsto_zero] at hs ht ⊢
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using ht.add hs)
    intro t
    exact (dist_triangle _ ((U t).symm x) _).trans (by rw [(U t).symm.isometry.dist_eq])
  simp only [hasDerivAt_iff_tendsto_slope_zero,zero_add,h₁,h₂,hu,hv] at hx hx' hy hy'
  have h₄ := (hx.inner (𝕜:=ℂ) hy').sub (hx'.inner (𝕜:=ℂ) hy)
  simp only [inner_neg_left,sub_neg_eq_add,orbit_eq] at h₄
  exact tendsto_nhds_unique h₄ (h₃.inner hz)

#print axioms orbit
end ADM.GraphKinematics
