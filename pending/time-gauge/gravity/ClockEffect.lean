import ConeHilbertTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Position effects after any contractive Hilbert-space observation

The successful outcomes are measurable sets in the output space. A
separate failure outcome accounts for norm lost by the contraction.
The effects have weak countable additivity on arbitrary matrix elements.
-/
noncomputable section
namespace ADM.Cone.KG.Observe.Measurement
open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace
set_option maxHeartbeats 800000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X}

abbrev Output (μ : Measure X) := Lp ℂ 2 μ

theorem output_norm (w : Output μ) : ‖w‖^2 = ∫ x, ‖w x‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm.trans ?_
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w x)).trans (Complex.ofReal_pow _ _).symm)

def restrictTo (hS : MeasurableSet S) (w : Output μ) : Output μ :=
  ((Lp.memLp w).indicator hS).toLp _

theorem restrict_ae (hS : MeasurableSet S) (w : Output μ) :
    ⇑(restrictTo hS w) =ᵐ[μ] S.indicator w := MemLp.coeFn_toLp _

theorem restrict_norm (hS : MeasurableSet S) (w : Output μ) : ‖restrictTo hS w‖ ≤ ‖w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrict_ae hS w] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

def projectLinear (μ : Measure X) (hS : MeasurableSet S) : Output μ →ₗ[ℂ] Output μ where
  toFun := restrictTo hS
  map_add' w u := by
    apply Lp.ext
    filter_upwards [restrict_ae hS (w+u), Lp.coeFn_add w u, restrict_ae hS w, restrict_ae hS u,
      Lp.coeFn_add (restrictTo hS w) (restrictTo hS u)] with x hd he hw hu h
    by_cases hx : x ∈ S <;> simp only [hd,h,Pi.add_apply,hw,hu,indicator_of_mem,indicator_of_notMem,
      hx,he,not_false_eq_true,zero_add]
  map_smul' c w := by
    apply Lp.ext
    filter_upwards [restrict_ae hS (c • w), Lp.coeFn_smul c w, restrict_ae hS w,
      Lp.coeFn_smul c (restrictTo hS w)] with x hd he hw h
    by_cases hx : x ∈ S <;> simp [hd,h,hw,hx,he]

def project (μ : Measure X) (hS : MeasurableSet S) : Output μ →L[ℂ] Output μ :=
  (projectLinear μ hS).mkContinuous 1 (fun w => by rw [one_mul]; exact restrict_norm hS w)

theorem project_inner (hS : MeasurableSet S) (w u : Output μ) :
    ⟪w,project μ hS u⟫_ℂ = ∫ x in S, ⟪w x,u x⟫_ℂ ∂μ := by
  rw [L2.inner_def,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [restrict_ae hS u] with x hx
  change ⟪w x,restrictTo hS u x⟫_ℂ = _
  by_cases h : x ∈ S <;> simp [hx,h]

theorem project_square (hS : MeasurableSet S) (w : Output μ) :
    ‖project μ hS w‖^2 = ∫ x in S, ‖w x‖^2 ∂μ := by
  rw [output_norm,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [restrict_ae hS w] with x hx
  change ‖restrictTo hS w x‖^2 = _
  by_cases h : x ∈ S <;> simp [hx,h]

theorem project_all (w : Output μ) : project μ MeasurableSet.univ w = w := by
  apply Lp.ext
  simpa only [indicator_univ] using restrict_ae MeasurableSet.univ w

#print axioms output_norm
#print axioms restrict_norm
#print axioms project_inner
#print axioms project_square
#print axioms project_all
end ADM.Cone.KG.Observe.Measurement
