import SliceSelectorAction

/-! # A positive exact compression with localized products -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap
variable {δ : ℝ}

theorem A_adjoint (δ : ℝ) (x : X) (G : Op E) : (A δ x G)† = A δ x (G†) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A_ae δ x G v,A_ae δ x (G†) u] with z hv hu
  rw [hv,hu]
  by_cases hz : z ∈ cell δ x
  · rw [if_pos hz,if_pos hz,inner_smul_left,inner_smul_right,adjoint_inner_right]
    simp
  · rw [if_neg hz,if_neg hz,inner_zero_left,inner_zero_right]

theorem A_self (δ : ℝ) (x : X) {G : Op E} (hg : IsSelfAdjoint G) :
    IsSelfAdjoint (A δ x G) := by
  rw [isSelfAdjoint_iff',A_adjoint,hg.adjoint_eq]

omit [CompleteSpace E] in
theorem A_nonneg (hd : 0 < δ) (x : X) {G : Op E}
    (hg : ∀ v, 0 ≤ (⟪v,G v⟫_ℂ).re) (u : H E) : 0 ≤ (⟪u,A δ x G u⟫_ℂ).re := by
  change 0 ≤ RCLike.re ⟪u,A δ x G u⟫_ℂ
  rw [L2.inner_def,← integral_re (L2.integrable_inner (𝕜:=ℂ) u (A δ x G u))]
  apply integral_nonneg_of_ae
  filter_upwards [A_ae δ x G u] with z hz
  change 0 ≤ (⟪u z,A δ x G u z⟫_ℂ).re
  rw [hz]
  by_cases hs : z ∈ cell δ x
  · rw [if_pos hs,inner_smul_right,Complex.re_ofReal_mul]
    exact mul_nonneg (price_pos hd).le (hg _)
  · simp [hs]

theorem A_compress (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) :
    compress (J E) (A δ x G) = G := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [compress_apply,adjoint_inner_right]
  change ⟪J E u,A δ x G (J E v)⟫_ℂ = _
  rw [L2.inner_def]
  calc
    _ = ∫ z, (cell δ x).indicator (fun _ => (price δ : ℂ) * ⟪u,G v⟫_ℂ) z ∂haar := by
      apply integral_congr_ae
      filter_upwards [A_ae δ x G (J E v),J_ae u,J_ae v] with z h₁ h₂ h₃
      rw [h₁,h₂,h₃]
      by_cases hz : z ∈ cell δ x
      · rw [if_pos hz,indicator_of_mem hz,inner_smul_right]
      · rw [if_neg hz,indicator_of_notMem hz,inner_zero_right]
    _ = _ := by
      rw [integral_indicator (cell_measurable δ x),setIntegral_const,← Complex.coe_smul,
        smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,price_mass hd hu,Complex.ofReal_one,one_mul]

omit [CompleteSpace E]

theorem A_mul (δ : ℝ) (x : X) (G K : Op E) :
    A δ x G * A δ x K = (price δ:ℂ) • A δ x (G*K) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [mul_apply,smul_apply]
  apply Lp.ext
  filter_upwards [A_ae δ x G (A δ x K u),A_ae δ x K u,A_ae δ x (G*K) u,
    Lp.coeFn_smul (price δ:ℂ) (A δ x (G*K) u)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,Pi.smul_apply,h₃]
  by_cases hz : z ∈ cell δ x
  · rw [if_pos hz,if_pos hz,if_pos hz,map_smul,mul_apply]
  · rw [if_neg hz,if_neg hz,smul_zero]

theorem moves (δ : ℝ) (G : Op E) :
    Reduction.Moves (J E) (T E) (fun x => A δ x G) := by
  intro d x v
  rw [equivariant,stable]

#print axioms A_adjoint
#print axioms A_nonneg
#print axioms A_compress
#print axioms A_mul
#print axioms moves
end ADM.Slice.Selector
