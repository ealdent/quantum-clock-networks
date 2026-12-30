import GowdyHistoryAction
import Mathlib.MeasureTheory.Group.Prod

/-! # Absolute group averaging for integrable L² histories

An area-preserving shear identifies the absolute integral of the
correlation kernel with an integral on two independent time axes.
No formal Dirac delta or finite temporal box is needed. -/
noncomputable section
namespace ADM.Gowdy.History
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem corr_ae (x y : Kin E) (a : ℝ) :
    ⟪x,shift a y⟫_ℂ = ∫ s : ℝ, ⟪x s,y (s-a)⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae a y] with s hs
  rw [hs]

theorem pair_integrable {x y : Kin E} (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
    Integrable (Function.uncurry fun (a s : ℝ) => ⟪x s,y (s-a)⟫_ℂ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h : Integrable (fun p : ℝ × ℝ => ⟪x p.1,y (-p.2)⟫_ℂ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Integrable.op_fst_snd (op := inner ℂ) continuous_inner
      ⟨1,fun z w => by simpa only [one_mul] using norm_inner_le_norm z w⟩ hx hy.comp_neg
  have hs := (measurePreserving_prod_sub_swap (volume : Measure ℝ) volume).integrable_comp_of_integrable h
  simpa only [Function.comp_def,Function.uncurry_def,neg_sub] using hs

theorem corr_integrable {x y : Kin E} (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
    Integrable (fun a : ℝ => ⟪x,shift a y⟫_ℂ) := by
  simp_rw [corr_ae]
  exact (pair_integrable hx hy).integral_prod_left

variable [CompleteSpace E]

theorem corr_integral {x y : Kin E} (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
    (∫ a : ℝ, ⟪x,shift a y⟫_ℂ) = ⟪∫ s : ℝ, x s, ∫ t : ℝ, y t⟫_ℂ := by
  simp_rw [corr_ae]
  rw [integral_integral_swap (pair_integrable hx hy)]
  have he (s : ℝ) :
      (∫ a : ℝ, ⟪x s,y (s-a)⟫_ℂ) = ⟪x s,∫ t : ℝ, y t⟫_ℂ := by
    rw [integral_inner (hy.comp_sub_left s),integral_sub_left_eq_self]
  simp_rw [he]
  rw [← inner_conj_symm (∫ s : ℝ, x s) (∫ t : ℝ, y t),← integral_inner hx,← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun _ => (inner_conj_symm _ _).symm)

#print axioms pair_integrable
#print axioms corr_integrable
#print axioms corr_integral
end ADM.Gowdy.History
