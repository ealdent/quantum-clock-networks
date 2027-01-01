import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! The factorization step of Douglas' lemma. We need only injective
contractions and existence of one preimage at a time. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

theorem image [CompleteSpace E] (g : Function.Injective T)
    (r : ∀ w, ‖R w‖ ≤ c*‖T w‖) (y : E) :
    ∃ z, ∀ w, inner ℂ z (T w) = inner ℂ y (R w) := by
  let p := LinearEquiv.ofInjective T.toLinearMap g
  let f := ((innerSL ℂ y).toLinearMap.comp R.toLinearMap).comp p.symm.toLinearMap
  have b (x : LinearMap.range T.toLinearMap) : ‖f x‖ ≤ ‖y‖*c*‖x‖ := by
    change ‖inner ℂ y (R (p.symm x))‖ ≤ _
    apply (norm_inner_le_norm _ _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have a : T (p.symm x) = x := LinearEquiv.ofInjective_symm_apply _ _
    exact (r _).trans_eq (by rw [a]; rfl)
  obtain ⟨q,hq,_⟩ := exists_extension_norm_eq _ (f.mkContinuous (‖y‖*c) b)
  refine ⟨(toDual ℂ E).symm q,fun w => ?_⟩
  rw [toDual_symm_apply]
  have a := hq (p w)
  change q (T w) = inner ℂ y (R (p.symm (p w))) at a
  rwa [p.symm_apply_apply] at a

end ClockFlow.Ratio
