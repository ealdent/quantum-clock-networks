import SliceSelectorTimes

/-! # The positive-operator bound, and its saturation by a static selector -/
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
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {δ : ℝ}

/-- The sharp upper bound uses just positivity and one diagonal matrix element. -/
theorem positive_bound {R : Op F} (hs : IsSelfAdjoint R)
    (hp : ∀ y, 0 ≤ (⟪y,R y⟫_ℂ).re) (w : F) :
    ‖R w‖^2 ≤ ‖R‖ * (⟪w,R w⟫_ℂ).re := by
  by_cases h : R = 0
  · simp [h]
  have hn : 0 < ‖R‖ := norm_pos_iff.mpr h
  have hi : ⟪w,R (R w)⟫_ℂ = ⟪R w,R w⟫_ℂ := by
    rw [← adjoint_inner_right R,hs.adjoint_eq]
  have hq : (⟪R w,R w⟫_ℂ).re = ‖R w‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hb : (⟪R w,R (R w)⟫_ℂ).re ≤ ‖R‖ * ‖R w‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,← mul_assoc,mul_comm ‖R‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
  have hh := hp ((‖R‖:ℂ) • w - R w)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,
    inner_smul_left,inner_smul_right,inner_smul_right,hi] at hh
  simp only [Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,hq] at hh
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [hb,hh]

theorem positive_output {R : Op F} {G : Op E} (I : E →ₗᵢ[ℂ] F)
    (hs : IsSelfAdjoint R) (hp : ∀ y, 0 ≤ (⟪y,R y⟫_ℂ).re)
    (hc : compress I R = G) (v : E) :
    ‖R (I v)‖^2 ≤ ‖R‖ * (⟪v,G v⟫_ℂ).re := by
  rw [← hc,compress_apply,adjoint_inner_right]
  exact positive_bound hs hp _

omit [CompleteSpace E] in
theorem identity_positive (hd : 0 < δ) (x : X) (u : H E) :
    0 ≤ (⟪u,A δ x (1 : Op E) u⟫_ℂ).re := by
  apply A_nonneg hd
  intro v
  rw [one_apply,show (⟪v,v⟫_ℂ).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  exact sq_nonneg _

theorem saturation (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (v : E) :
    ‖A δ x 1 (J E v)‖^2 = ‖A δ x (1 : Op E)‖ * ‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz]
  letI : Nontrivial E := ⟨⟨v,0,hz⟩⟩
  rw [output_sq hd hu,cost hd hu,one_apply,norm_one,mul_one]

#print axioms positive_output
#print axioms identity_positive
#print axioms saturation
end ADM.Slice.Selector
