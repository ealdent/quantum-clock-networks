import SliceConfidenceEventBinary

/-! # Interference and normalization for two branches of a Hilbert space state -/
noncomputable section
namespace ADM.Slice.Branch
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x y : E} {α β : ℂ} {ε : ℝ} {A : Op E}

/-- The unnormalized Born weight of an event. -/
def born (A : Op E) (x : E) := (⟪x,A x⟫_ℂ).re

def normalized (z : E) : E := (‖z‖:ℂ)⁻¹ • z

theorem normalized_unit {z : E} (hz : z ≠ 0) : ‖normalized z‖ = 1 := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem born_scale (A : Op E) (a : ℂ) (z : E) :
    born A (a • z) = ‖a‖^2 * born A z := by
  rw [born,map_smul,inner_smul_left,inner_smul_right,←mul_assoc,mul_comm (conj a),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,born]

@[simp] theorem born_one (x : E) : born 1 x = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem restore (A : Op E) (z : E) : born A z = ‖z‖^2 * born A (normalized z) := by
  have he : (‖z‖:ℂ) • normalized z = z := by
    by_cases hz : z = 0
    · simp [hz,normalized]
    rw [normalized,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hz)),one_smul]
  have ht := born_scale A (‖z‖:ℂ) (normalized z)
  rwa [he,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at ht

/-- This estimate avoids dividing the error by a potentially small norm. -/
theorem normalized_error (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2) (z : E) :
    |born A (normalized z) - born A z| ≤ |‖z‖^2 - 1| := by
  have hn : ‖normalized z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz,normalized]
    exact (normalized_unit hz).le
  have hp := hA (normalized z)
  have hu : born A (normalized z) ≤ 1 := hp.2.trans (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [restore A z,← one_sub_mul,abs_mul,abs_of_nonneg hp.1,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

theorem born_add [CompleteSpace E] (ha : IsSelfAdjoint A) (x y : E) :
    born A (x+y) = born A x + born A y + 2 * (⟪x,A y⟫_ℂ).re := by
  have he : (⟪y,A x⟫_ℂ).re = (⟪x,A y⟫_ℂ).re := by
    have h : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := ha.isSymmetric _ _
    rw [← h,← inner_conj_symm,Complex.conj_re]
  simp only [born,map_add,inner_add_left,inner_add_right,Complex.add_re,he]
  ring

theorem interference [CompleteSpace E] (ha : IsSelfAdjoint A)
    (hw : ‖α‖^2 + ‖β‖^2 = 1) (x y : E) :
    |born A (α • x + β • y) - (‖α‖^2 * born A x + ‖β‖^2 * born A y)| ≤
      ‖⟪x,A y⟫_ℂ‖ := by
  rw [born_add ha,born_scale,born_scale,add_sub_cancel_left,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,
    ←mul_assoc,←mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    nlinarith only [hw,sq_nonneg (‖α‖-‖β‖)])

theorem norm_interference [CompleteSpace E] (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hw : ‖α‖^2 + ‖β‖^2 = 1) :
    |‖α • x + β • y‖^2 - 1| ≤ ‖⟪x,y⟫_ℂ‖ := by
  have hs : IsSelfAdjoint (1 : Op E) := star_one _
  simpa only [born_one,hx,hy,one_pow,mul_one,hw,ContinuousLinearMap.one_apply] using
    interference hs hw x y

/-- A common failure event remains unlikely, without branch separation.
Only positivity of the quadratic form is needed. -/
theorem both (hA : ∀ v, 0 ≤ born A v) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : born A x ≤ ε) (hn : born A y ≤ ε) :
    born A (α • x + β • y) ≤ 2 * ε := by
  have he (u v : E) : born A (u+v) + born A (u-v) = 2 * (born A u + born A v) := by
    simp only [born,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  have hh := he (α • x) (β • y)
  rw [born_scale,born_scale] at hh
  have ha := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖α‖)
  have hb := mul_le_mul_of_nonneg_left hn (sq_nonneg ‖β‖)
  linarith only [ha,hb,hh,hA (α • x - β • y),congrArg (fun u : ℝ => u*ε) hw]

theorem both_normalized (hA : ∀ v, 0 ≤ born A v) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : born A x ≤ ε) (hn : born A y ≤ ε) (hz : 1/2 ≤ ‖α • x + β • y‖^2) :
    born A (normalized (α • x + β • y)) ≤ 4 * ε := by
  have he := both hA hw hp hn
  rw [restore] at he
  linarith only [he,mul_le_mul_of_nonneg_right hz (hA (normalized (α • x + β • y)))]

#print axioms normalized_error
#print axioms interference
#print axioms norm_interference
#print axioms both
#print axioms both_normalized
end ADM.Slice.Branch
