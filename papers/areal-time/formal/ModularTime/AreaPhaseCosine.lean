import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A sharp lower support for the cosine in terms of the second moment
of an unwrapped phase. The support is global, including beyond one turn. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 950000

private theorem sine_chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    x * sin y ≤ y * sin x := by
  rcases (hx.trans hxy).eq_or_lt with h | h
  · rw [← h, sin_zero, mul_zero, zero_mul]
  have h1 := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    ⟨h.le, hy⟩ (sub_nonneg.mpr ((div_le_one h).mpr hxy)) (div_nonneg hx h.le)
  simp [smul_eq_mul, div_mul_cancel₀ x h.ne'] at h1
  rw [mul_comm y, ← div_le_iff₀ h, mul_div_right_comm]
  exact h1

def sinSlope (a : ℝ) : ℝ := if a = 0 then 1 else sin a/a

theorem slope_nonneg {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) : 0 ≤ sinSlope a := by
  unfold sinSlope
  split
  · exact zero_le_one
  · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2) ha.1

private theorem on_segment {a : ℝ} (ha : a ∈ Icc (0:ℝ) π)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) :
    cos a + sinSlope a * (a^2-t^2)/2 ≤ cos t := by
  rcases ha.1.eq_or_lt with h | hp
  · rw [← h,sinSlope,if_pos rfl,cos_zero]
    linarith only [one_sub_sq_div_two_le_cos (x:=t)]
  let F := fun x : ℝ => a * cos x + sin a * (x^2/2)
  have hd (x : ℝ) : HasDerivAt F (x * sin a - a * sin x) x := by
    convert ((hasDerivAt_cos x).const_mul a).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul (sin a)) using 1
    norm_num
    ring
  have hF : F a ≤ F t := by
    rcases le_total t a with h | h
    · have hm : AntitoneOn F (Icc 0 a) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).hasDerivWithinAt)
        intro x hx
        obtain ⟨hx0,hxa⟩ := mem_Icc.mp (interior_subset hx)
        exact sub_nonpos.mpr (sine_chord hx0 hxa ha.2)
      exact hm ⟨ht.1,h⟩ (right_mem_Icc.mpr hp.le) h
    · have hm : MonotoneOn F (Icc a π) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).hasDerivWithinAt)
        intro x hx
        obtain ⟨hxa,hxp⟩ := mem_Icc.mp (interior_subset hx)
        exact sub_nonneg.mpr (sine_chord hp.le hxa hxp)
      exact hm (left_mem_Icc.mpr ha.2) ⟨h,ht.2⟩ h
  unfold F at hF
  rw [sinSlope,if_neg hp.ne']
  field_simp
  linarith only [hF]

theorem cosine_support {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) (t : ℝ) :
    cos a + sinSlope a * (a^2-t^2)/2 ≤ cos t := by
  rcases le_total |t| π with ht | ht
  · simpa only [cos_abs,sq_abs] using on_segment ha (t:=|t|) ⟨abs_nonneg t,ht⟩
  have hh := on_segment ha (right_mem_Icc.mpr pi_pos.le)
  rw [cos_pi] at hh
  have hp : π^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ pi_pos.le ht 2
  linarith only [hh,neg_one_le_cos t,mul_le_mul_of_nonneg_left hp (slope_nonneg ha)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem mean_cosine {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) {f : α → ℝ}
    (h2 : Integrable (fun t => f t ^ 2) μ)
    (hc : Integrable (fun t => cos (f t)) μ)
    (hb : (∫ t, f t ^ 2 ∂μ) ≤ a^2) :
    cos a ≤ ∫ t, cos (f t) ∂μ := by
  have hi := (integrable_const (μ:=μ) (cos a)).add
    ((((integrable_const (μ:=μ) (a^2)).sub h2).const_mul (sinSlope a)).div_const 2)
  apply le_trans _ (integral_mono hi hc (fun t => cosine_support ha (f t)))
  simp only [Pi.add_apply,Pi.sub_apply] at *
  rw [integral_add (integrable_const _) (by exact
    (((integrable_const _).sub h2).const_mul _).div_const _), integral_div,
    integral_const_mul, integral_sub (integrable_const _) h2]
  have hconst (r : ℝ) : (∫ _x : α, r ∂μ) = r := by simp
  rw [hconst, hconst]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (slope_nonneg ha)
    (sub_nonneg.mpr hb)) (by norm_num))

end ModularTime.Gowdy.HistoryReader
