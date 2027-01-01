import SliceControl

/-! # Sums and products of controlled readings and their commutants -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {A : Type*} [NormedRing A] {R : A → ℝ → Prop} {Y Z b : A} {L M : ℝ}

theorem Controlled.central (h : Controlled R Y L) (hb : ∀ X w, R X w → Commute X b) :
    Commute Y b := by
  have he := h.estimate b 0 le_rfl fun X w hw => by simp [defect,(hb X w hw).eq]
  rw [mul_zero] at he
  have h0 := le_antisymm he (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

theorem Controlled.add (h : Controlled R Y L) (k : Controlled R Z M) :
    Controlled R (Y + Z) (2 * (L + M)) := by
  refine ⟨mul_nonneg (by norm_num) (add_nonneg h.nonneg k.nonneg), fun b d hd hs => ?_⟩
  have e : (Y+Z)*b - b*(Y+Z) = (Y*b-b*Y)+(Z*b-b*Z) := by
    rw [add_mul, mul_add]
    abel
  rw [defect, e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have h₁ := h.estimate b d hd hs
  have h₂ := k.estimate b d hd hs
  unfold defect at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (‖Y*b-b*Y‖ - ‖Z*b-b*Z‖)]

theorem Controlled.mul (h : Controlled R Y L) (k : Controlled R Z M) :
    Controlled R (Y * Z) (2 * (‖Y‖^2 * M + ‖Z‖^2 * L)) := by
  have hL := h.nonneg
  have hM := k.nonneg
  refine ⟨by positivity, fun b d hd hs => ?_⟩
  have e : Y*Z*b - b*(Y*Z) = Y*(Z*b-b*Z)+(Y*b-b*Y)*Z := by
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  rw [defect,e]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) 2).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.estimate b d hd hs) (sq_nonneg ‖Z‖)
  have h₂ := mul_le_mul_of_nonneg_left (k.estimate b d hd hs) (sq_nonneg ‖Y‖)
  unfold defect at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (‖Y‖ * ‖Z*b-b*Z‖ - ‖Y*b-b*Y‖ * ‖Z‖)]
#print axioms Controlled.central
#print axioms Controlled.add
#print axioms Controlled.mul

end ADM.Slice
