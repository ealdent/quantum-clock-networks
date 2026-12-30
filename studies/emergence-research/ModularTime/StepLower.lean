import ModularTime.StepDisambiguate
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

theorem invisible (L : E →ₗ[ℝ] (Fin q → ℂ)) (few : 2*q < Module.finrank ℝ E)
    {r : ℝ} (hr : 0<r) :
    ∃ x, x ≠ 0 ∧ ‖x‖<r ∧ L x=0 := by
  have non : ¬Function.Injective L := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi_fintype,Complex.finrank_real_complex,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at non
  push Not at non
  obtain ⟨x,hx,nz⟩ := non
  have pos := norm_pos_iff.mpr nz
  have p := div_pos (half_pos hr) pos
  refine ⟨(r/2/‖x‖) • x,smul_ne_zero p.ne' nz,?_,by rw [map_smul,hx,smul_zero]⟩
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos p,div_mul_cancel₀ _ pos.ne',half_lt_self_iff]

theorem indistinguishable {X : Type*} (L : X → E →ₗ[ℝ] ℂ)
    (separates : ∀ x, (∀ w, L w x=0) → x=0) (settings : Fin q → X)
    (few : 2*q < Module.finrank ℝ E) {r : ℝ} (hr : 0<r) :
    ∃ x, x≠0 ∧ ‖x‖<r ∧ (∀ i, L (settings i) x=0) ∧ ∃ w, L w x ≠ 0 := by
  obtain ⟨x,hx,hb,he⟩ := invisible (LinearMap.pi (fun i => L (settings i))) few hr
  exact ⟨x,hx,hb,fun i => congrFun he i,by
    by_contra! h
    exact hx (separates x h)⟩

end ModularTime.ReturnSteps

