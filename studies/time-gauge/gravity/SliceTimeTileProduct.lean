import SliceTimeTileIntegral

/-! # Rectangle integrals of the skew kernel -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem rectangle {f k : ℝ → Op E} (hf : Integrable f μ) (hk : Integrable k μ) :
    (∫ z, f z.1 * k z.2 ∂square) = (∫ u, f u ∂μ) * (∫ u, k u ∂μ) := by
  let L := ContinuousLinearMap.mul ℝ (Op E)
  rw [integral_prod _ (hf.mul_prod hk)]
  refine Eq.trans ?_ ((L.flip (∫ u, k u ∂μ)).integral_comp_comm hf)
  exact integral_congr_ae (Eventually.of_forall fun u => (L (f u)).integral_comp_comm hk)

theorem skew_rectangle {f k : ℝ → Op E} (hf : Integrable f μ) (hk : Integrable k μ)
    (v w : E) :
    (∫ z, ⟪v, (f z.1 * k z.2 - k z.2 * f z.1) w⟫_ℂ ∂square) =
      ⟪v, ((∫ u, f u ∂μ) * (∫ u, k u ∂μ) - (∫ u, k u ∂μ) * (∫ u, f u ∂μ)) w⟫_ℂ := by
  let L := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ E w)
  have h₁ := hf.mul_prod hk
  have h₂ : Integrable (fun z => k z.2 * f z.1) square := (hk.mul_prod hf).swap
  have hswap : (∫ z, k z.2 * f z.1 ∂square) = ∫ z, k z.1 * f z.2 ∂square :=
    integral_prod_swap (fun z : ℝ × ℝ => k z.1 * f z.2)
  refine (L.integral_comp_comm (h₁.sub h₂)).trans ?_
  change L (∫ z, f z.1 * k z.2 - k z.2 * f z.1 ∂square) = _
  rw [integral_sub h₁ h₂, hswap, rectangle hf hk, rectangle hk hf]
  rfl

theorem integral_bracket (g : Regular G V) (hR : 0 < R)
    (hr : r ∈ Icc a (a+4*R)) (ht : t ∈ Icc a (a+4*R)) (v w : E) :
    (∫ z, ⟪v,(cut G V a R r z.1 * cut G V a R t z.2 -
      cut G V a R t z.2 * cut G V a R r z.1) w⟫_ℂ ∂square) =
      ⟪v,(G r * G t - G t * G r) w⟫_ℂ := by
  rw [skew_rectangle (cut_integrable g hR a r) (cut_integrable g hR a t),
    cut_integral g hR hr, cut_integral g hR ht]

#print axioms skew_rectangle
#print axioms integral_bracket
end ADM.Slice.TimeTile
