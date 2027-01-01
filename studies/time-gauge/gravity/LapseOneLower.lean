import LapseOneBaire

/-! # Lower semicontinuity detected on the common domain -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

open TorusSpace
open Quantum.JetWard.Regulated (Jets jet jet_step jet_smul)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem matrix_bound (x y : E) : |realPair x y| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Norm probes from a possibly nondense test domain suffice if the
output has first been compressed to the closure of that domain. -/
theorem detects {D : Submodule ℂ E} {x : E} (hx : x ∈ D.topologicalClosure)
    {C : ℝ} (hc : 0 ≤ C) (h : C < ‖x‖) :
    ∃ y : D, C * ‖y.val‖ < realPair x y.val := by
  change x ∈ (D.topologicalClosure : Set E) at hx
  rw [Submodule.topologicalClosure_coe] at hx
  let U := {y : E | C * ‖y‖ < realPair x y}
  have hu : IsOpen U := isOpen_lt (by fun_prop) (by unfold realPair; fun_prop)
  have hxx : realPair x x = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  have hU : x ∈ U := (mul_lt_mul_of_pos_right h (hc.trans_lt h)).trans_eq
    ((sq _).symm.trans hxx.symm)
  obtain ⟨y,h1,h2⟩ := mem_closure_iff.mp hx U hu hU
  exact ⟨⟨y,h2⟩,h1⟩

theorem lower_test {D : Submodule ℂ E} {T : R →ₗ[ℝ] E}
    (hr : ∀ p, T p ∈ D.topologicalClosure)
    (hw : ∀ y : D, ∃ B : ℝ, 0 ≤ B ∧ ∀ δ, 0 < δ → ∀ p, Jets 0 δ p →
      |realPair (T p) y.val| ≤ δ * B) : Lower T := by
  intro p C hC
  by_cases h : C < 0
  · exact ⟨1,one_pos,fun g _ => h.trans_le (norm_nonneg _)⟩
  obtain ⟨y,hy⟩ := detects (hr p) (le_of_not_gt h) hC
  obtain ⟨B,hb,hB⟩ := hw y
  let δ := (realPair (T p) y.val - C * ‖y.val‖)/(1+B)
  have hd : 0 < δ := div_pos (sub_pos.mpr hy) (by positivity)
  have he : δ * (1+B) = realPair (T p) y.val - C * ‖y.val‖ :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,fun g hg => ?_⟩
  have hh := (abs_le.mp (hB δ hd _ hg)).1
  rw [map_sub,show realPair (T g - T p) y.val = realPair (T g) y.val -
    realPair (T p) y.val by simp only [realPair,inner_sub_left,Complex.sub_re]] at hh
  have hb' := (le_abs_self _).trans (matrix_bound (T g) y.val)
  apply lt_of_mul_lt_mul_right _ (norm_nonneg y.val)
  linarith only [he,hd,hh,hb']
#print axioms matrix_bound
#print axioms detects
#print axioms lower_test

end ADM.LapseShell.One
