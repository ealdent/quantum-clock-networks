import DiffJetInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! # Realizing small perturbations by genuine diffeomorphisms -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem invertible_near_id {A : E →L[ℝ] E} (h : ‖A - ContinuousLinearMap.id ℝ E‖ < 1) :
    A.IsInvertible := by
  have e : ‖(1 : E →L[ℝ] E) - A‖ < 1 := by rw [norm_sub_rev]; exact h
  have u := isUnit_one_sub_of_norm_lt_one e
  rw [sub_sub_cancel] at u
  obtain ⟨w,rfl⟩ := u
  exact .of_inverse (g := ↑(w⁻¹)) w.mul_inv w.inv_mul

/-- A uniform derivative estimate gives a smooth global inverse on the covering space. -/
theorem diffeo_near_id [Nontrivial E] {f : E → E} (hf : ContDiff ℝ ∞ f)
    {c : ℝ≥0} (hc : c < 1) (h : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ e : E ≃ₜ E, ⇑e = f ∧ ContDiff ℝ ∞ e.symm := by
  have d := hf.differentiable (WithTop.coe_le_coe.mpr le_top)
  let A := ContinuousLinearEquiv.refl ℝ E
  have a : ApproximatesLinearOn f (A : E →L[ℝ] E) Set.univ c :=
    fun x hx y hy => (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => d z) (fun z _ => h z) hy hx
  have he : c < ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ := by
    change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    exact hc
  let e := a.toHomeomorph f (f' := A) (Or.inr he)
  have eq : ⇑e = f := rfl
  refine ⟨e,eq,?_⟩
  have inv (x : E) : (fderiv ℝ f x).IsInvertible :=
    invertible_near_id ((h x).trans_lt (show (c : ℝ) < 1 from hc))
  choose L hL using inv
  apply e.contDiff_symm (f₀' := L) _ (eq.symm ▸ hf)
  intro x
  rw [eq,hL x]
  exact (d x).hasFDerivAt

#print axioms invertible_near_id
#print axioms diffeo_near_id
end ADM.DiffJet
