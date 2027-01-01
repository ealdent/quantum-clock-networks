import ClockEffect

/-! # Positive operator-valued measure with a separate failure outcome -/
noncomputable section
namespace ADM.Cone.KG.Observe.Measurement
open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace
set_option maxHeartbeats 820000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  (B : H →L[ℂ] Output μ)

def effect (hS : MeasurableSet S) : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint B).comp ((project μ hS).comp B)

def failure : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - effect B MeasurableSet.univ

theorem matrix (hS : MeasurableSet S) (w u : H) :
    ⟪w,effect B hS u⟫_ℂ = ∫ x in S, ⟪B w x,B u x⟫_ℂ ∂μ := by
  rw [effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,project_inner]

theorem countable {ι : Type} [Countable ι] {A : ι → Set X}
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (w u : H) :
    HasSum (fun i => ⟪w,effect B (hm i) u⟫_ℂ)
      ⟪w,effect B (MeasurableSet.iUnion hm) u⟫_ℂ := by
  simp only [matrix]
  exact hasSum_integral_iUnion hm hd (L2.integrable_inner (𝕜 := ℂ) (B w) (B u)).integrableOn

theorem born (hS : MeasurableSet S) (w : H) :
    ⟪w,effect B hS w⟫_ℂ = (↑(‖project μ hS (B w)‖^2 : ℝ) : ℂ) := by
  rw [matrix,project_square,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B w x)).trans (Complex.ofReal_pow _ _).symm)

theorem effect_nonneg (hS : MeasurableSet S) (w : H) :
    0 ≤ (⟪w,effect B hS w⟫_ℂ).re := by
  rw [born,Complex.ofReal_re]
  exact sq_nonneg _

theorem success (w : H) :
    ⟪w,effect B MeasurableSet.univ w⟫_ℂ = (↑(‖B w‖^2 : ℝ) : ℂ) := by
  rw [born, project_all]

theorem normalized : effect B MeasurableSet.univ + failure B = ContinuousLinearMap.id ℂ H := by
  rw [failure,add_sub_cancel]

theorem failure_eq (w : H) :
    ⟪w,failure B w⟫_ℂ = (↑(‖w‖^2 - ‖B w‖^2 : ℝ) : ℂ) := by
  rw [failure,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,inner_sub_right,
    success,inner_self_eq_norm_sq_to_K,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow]
  rfl

theorem failure_nonneg (hc : ∀ w, ‖B w‖ ≤ ‖w‖) (w : H) :
    0 ≤ (⟪w,failure B w⟫_ℂ).re := by
  rw [failure_eq, Complex.ofReal_re]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc w) 2)

theorem success_pos (hi : Function.Injective B) {w : H} (hw : w ≠ 0) :
    0 < (⟪w,effect B MeasurableSet.univ w⟫_ℂ).re := by
  rw [success, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr (fun h => hw (hi (h.trans (map_zero B).symm)))) 2

#print axioms matrix
#print axioms countable
#print axioms born
#print axioms effect_nonneg
#print axioms success
#print axioms normalized
#print axioms failure_eq
#print axioms failure_nonneg
#print axioms success_pos
end ADM.Cone.KG.Observe.Measurement
