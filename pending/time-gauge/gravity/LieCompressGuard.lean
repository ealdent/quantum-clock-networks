import LieCompressDiagonal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! # A product-norm cost forced by uniform convergence to trivial pulses -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}

omit [CompleteSpace X] in
theorem real_evolve (A : Op X) (t : ℝ) :
    evolve A t = exp ℝ (t • (Complex.I • A)) := by
  rw [evolve,← Complex.coe_smul,smul_smul,NormedSpace.exp_eq_exp ℝ ℂ]

theorem evolve_deriv (A : Op X) (x : X) (t : ℝ) :
    HasDerivAt (fun s => evolve A s x) (Complex.I • A (evolve A t x)) t := by
  simp_rw [real_evolve]
  exact ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (Complex.I • A) t)

private theorem orbit_deriv {A : Op X} (h : IsSelfAdjoint A) (x y : X) (t : ℝ) :
    HasDerivAt (fun s => ⟪y,evolve A s x⟫_ℂ - s • (Complex.I * ⟪A y,x⟫_ℂ))
      (Complex.I * ⟪A y,evolve A t x - x⟫_ℂ) t := by
  have hd := ((hasDerivAt_const t y).inner ℂ (evolve_deriv A x t)).sub
    ((hasDerivAt_id' t).smul_const (Complex.I * ⟪A y,x⟫_ℂ))
  have hh (z : X) : ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ := by
    rw [← adjoint_inner_left,h.adjoint_eq]
  simpa only [inner_zero_left,add_zero,inner_smul_right,hh,one_smul,
    inner_sub_right,mul_sub] using hd

/-- A vector kept within δ of itself at every time pairs weakly with
the range of the generator. No spectral representation is needed. -/
theorem range_pairing {A : Op X} (hA : IsSelfAdjoint A) {x : X}
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ t, ‖evolve A t x - x‖ ≤ δ) (y : X) :
    ‖⟪x,A y⟫_ℂ‖ ≤ ‖A y‖*δ := by
  let z := Complex.I * ⟪A y,x⟫_ℂ
  let F := fun s : ℝ => ⟪y,evolve A s x⟫_ℂ - s • z
  let D := fun s : ℝ => Complex.I * ⟪A y,evolve A s x-x⟫_ℂ
  have hF (t) : HasDerivAt F (D t) t := orbit_deriv hA x y t
  have hd (t : ℝ) : ‖D t‖ ≤ ‖A y‖*δ := by
    unfold D
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _))
  have hzero : F 0 = ⟪y,x⟫_ℂ := by simp [F,evolve,NormedSpace.exp_zero]
  have hz : ‖z‖ = ‖⟪x,A y⟫_ℂ‖ := by
    unfold z
    rw [norm_mul,Complex.norm_I,one_mul,norm_inner_symm]
  have boundT (t : ℝ) (ht : 0 < t) : (‖⟪x,A y⟫_ℂ‖ - ‖A y‖*δ)*t ≤ ‖y‖*δ := by
    have hl := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hF r).hasDerivWithinAt) (fun r _ => hd r) (Set.mem_univ 0) (Set.mem_univ t)
    rw [hzero,sub_zero,Real.norm_eq_abs,abs_of_pos ht] at hl
    have hh : ‖⟪y,evolve A t x⟫_ℂ - ⟪y,x⟫_ℂ‖ ≤ ‖y‖*δ := by
      rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _))
    have hr := norm_sub_le (⟪y,evolve A t x⟫_ℂ - ⟪y,x⟫_ℂ) (F t - ⟪y,x⟫_ℂ)
    rw [sub_sub_sub_cancel_right,show ⟪y,evolve A t x⟫_ℂ - F t = t • z from
      sub_sub_cancel _ _,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hz] at hr
    linarith only [hr,hh,hl]
  by_contra! h
  have hk := sub_pos.mpr h
  have ht := boundT ((‖y‖*δ + 1)/(‖⟪x,A y⟫_ℂ‖ - ‖A y‖*δ)) (by positivity)
  rw [mul_div_cancel₀ _ hk.ne'] at ht
  linarith only [ht]

#print axioms real_evolve
#print axioms evolve_deriv
#print axioms range_pairing
end ADM.Quantum.LieCompress
