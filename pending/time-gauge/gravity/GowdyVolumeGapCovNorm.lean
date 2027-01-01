import GowdyVolumeGapCovBase

/-! # Optimal one-event contrast

Polarization recovers the operator norm from the probabilities of a
single event on unit inputs. Attainment of the supremum is unnecessary. -/
noncomputable section
namespace ADM.Gowdy.VolumeGapCov
open History MeasureTheory Set VolumeProp VolumeCrossing
open scoped InnerProductSpace
set_option maxHeartbeats 960000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem normalize {x : E} (hx : x ≠ 0) :
    ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem unit_pair {x : E} (hx : x ≠ 0) :
    ∃ y : E, ‖y‖ = 1 ∧ RCLike.re ⟪x,y⟫_ℂ = ‖x‖ := by
  refine ⟨_,normalize hx,?_⟩
  rw [inner_smul_right,← Complex.ofReal_inv]
  change ((↑(‖x‖⁻¹) : ℂ) * ⟪x,x⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul]
  change ‖x‖⁻¹ * RCLike.re ⟪x,x⟫_ℂ = _
  rw [inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_mul]

variable [CompleteSpace E] (P Q : VolumeSpectral.Family E)
    {S : Set ℝ} (hS : MeasurableSet S)

private theorem term (x y : E) :
    ⟪P.event hS x,P.event hS y⟫_ℂ = ⟪P.event hS x,y⟫_ℂ := by
  rw [P.event_inner,P.event_idem,← P.event_inner]

private theorem diagonal (x : E) :
    RCLike.re ⟪(P.event hS - Q.event hS) x,x⟫_ℂ =
      ‖P.event hS x‖^2 - ‖Q.event hS x‖^2 := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,map_sub,
    ← term P hS x x,← term Q hS x x,inner_self_eq_norm_sq,inner_self_eq_norm_sq]

private theorem polarize (x y : E) :
    4 * RCLike.re ⟪(P.event hS - Q.event hS) x,y⟫_ℂ =
      (‖P.event hS (x+y)‖^2 - ‖Q.event hS (x+y)‖^2) -
      (‖P.event hS (x-y)‖^2 - ‖Q.event hS (x-y)‖^2) := by
  simp only [map_add,map_sub,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),
    term,ContinuousLinearMap.sub_apply,inner_sub_left]
  ring

private theorem homogenize {C : ℝ}
    (hb : ∀ x, ‖x‖ = 1 → |‖P.event hS x‖^2 - ‖Q.event hS x‖^2| ≤ C) (x : E) :
    |‖P.event hS x‖^2 - ‖Q.event hS x‖^2| ≤ C * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  let c := (‖x‖ : ℂ)⁻¹
  have hc : ‖c‖ * ‖x‖ = 1 := (norm_smul c x).symm.trans (normalize hx)
  have h := hb (c • x) (normalize hx)
  rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,← mul_sub,
    abs_mul,abs_of_nonneg (sq_nonneg _)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖))
  rw [mul_comm (‖c‖^2),mul_assoc,← mul_pow,hc,one_pow,mul_one]

private theorem upper {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖x‖ = 1 → |‖P.event hS x‖^2 - ‖Q.event hS x‖^2| ≤ C) :
    ‖P.event hS - Q.event hS‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro x hx
  by_cases hz : (P.event hS - Q.event hS) x = 0
  · rwa [hz,norm_zero]
  obtain ⟨y,hy,he⟩ := unit_pair hz
  have hp := (abs_le.mp (homogenize P Q hS hb (x+y))).2
  have hm := (abs_le.mp (homogenize P Q hS hb (x-y))).1
  have hh := polarize P Q hS x y
  rw [he] at hh
  have hs := parallelogram_law_with_norm ℂ x y
  rw [hx,hy] at hs
  linarith only [hh,hp,hm,congrArg (C * ·) hs]

/-- This supremum compares probabilities in the same input. -/
theorem norm_eq_sSup (hu : ∃ x : E, ‖x‖ = 1) :
    ‖P.event hS - Q.event hS‖ =
      sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = |‖P.event hS x‖^2 - ‖Q.event hS x‖^2|} := by
  obtain ⟨v,hv⟩ := hu
  symm
  refine IsLUB.csSup_eq ⟨?_,?_⟩ ⟨_,v,hv,rfl⟩
  · rintro r ⟨x,hx,rfl⟩
    rw [← diagonal P Q hS]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,mul_one]
    exact ((P.event hS - Q.event hS).le_opNorm x).trans_eq (by rw [hx,mul_one])
  · intro C hC
    have hb (x : E) (hx : ‖x‖ = 1) :
        |‖P.event hS x‖^2 - ‖Q.event hS x‖^2| ≤ C := hC ⟨x,hx,rfl⟩
    exact upper P Q hS ((abs_nonneg _).trans (hb v hv)) hb

#print axioms norm_eq_sSup

end ADM.Gowdy.VolumeGapCov
