import SliceSelectorCompress

/-! # Exact operator, physical input and auxiliary output costs -/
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

theorem output_pair (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G K : Op E) (v w : E) :
    ⟪A δ x G (J E v),A δ x K (J E w)⟫_ℂ = (price δ:ℂ) * ⟪G v,K w⟫_ℂ := by
  have hi : ⟪J E v,A δ x (G†*K) (J E w)⟫_ℂ = ⟪G v,K w⟫_ℂ := by
    have hp := congrArg (fun R : Op E => ⟪v,R w⟫_ℂ) (A_compress hd hu x (G† * K))
    dsimp only at hp
    rw [compress_apply,adjoint_inner_right,mul_apply,adjoint_inner_right] at hp
    exact hp
  rw [← adjoint_inner_right (A δ x G),A_adjoint,← mul_apply,A_mul,smul_apply,
    inner_smul_right,hi]

theorem output_sq (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) (v : E) :
    ‖A δ x G (J E v)‖^2 = price δ * ‖G v‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),output_pair hd hu]
  exact (Complex.re_ofReal_mul _ _).trans (congrArg (price δ * ·) (inner_self_eq_norm_sq (𝕜:=ℂ) _))

theorem output (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) (v : E) :
    ‖A δ x G (J E v)‖ = Real.sqrt (price δ) * ‖G v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (A δ x G (J E v))),output_sq hd hu,
    Real.sqrt_mul (price_pos hd).le,Real.sqrt_sq (norm_nonneg _)]

theorem excess (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) (v : E) :
    ‖A δ x G (J E v) - J E (G v)‖^2 = (price δ - 1) * ‖G v‖^2 := by
  have hi : ⟪A δ x G (J E v),J E (G v)⟫_ℂ = ⟪G v,G v⟫_ℂ := by
    have hp := congrArg (fun R : Op E => ⟪R v,G v⟫_ℂ) (A_compress hd hu x G)
    dsimp only at hp
    rw [compress_apply,adjoint_inner_left] at hp
    exact hp
  rw [norm_sub_sq (𝕜:=ℂ),hi,inner_self_eq_norm_sq,output_sq hd hu,LinearIsometry.norm_map]
  ring

omit [CompleteSpace E] in
theorem upper (hd : 0 < δ) (x : X) (G : Op E) : ‖A δ x G‖ ≤ price δ * ‖G‖ := by
  apply (A δ x G).opNorm_le_bound (mul_nonneg (price_pos hd).le (norm_nonneg _))
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [A_ae δ x G v] with z hz
  rw [hz]
  by_cases hs : z ∈ cell δ x
  · rw [if_pos hs,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (price_pos hd),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.le_opNorm _) (price_pos hd).le
  · rw [if_neg hs,norm_zero]
    exact mul_nonneg (mul_nonneg (price_pos hd).le (norm_nonneg _)) (norm_nonneg _)

theorem cost (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) :
    ‖A δ x G‖ = price δ * ‖G‖ := by
  refine le_antisymm (upper hd x G) ?_
  rw [mul_comm (price δ),← le_div_iff₀ (price_pos hd)]
  apply G.opNorm_le_bound (div_nonneg (norm_nonneg _) (price_pos hd).le)
  intro v
  have hp := price_pos hd
  have h := (A δ x G).le_opNorm (A δ x 1 (J E v))
  rw [← mul_apply,A_mul,mul_one,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,output hd hu,output hd hu,one_apply] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hp)).mp
  convert h using 1 <;> ring

#print axioms output
#print axioms excess
#print axioms cost
end ADM.Slice.Selector
