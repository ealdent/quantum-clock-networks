import ModularTime.AreaClockSlope
import ModularTime.AreaClockDiagnostic

/-! A preliminary measurement sets the strength of later meters.
The law below can be conditional on all field readouts. A centered
pointer adds its variance even for a clipped loss. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open Real MeasureTheory Set
set_option maxHeartbeats 1400000
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {x y t d τ c : ℝ}

theorem reciprocal (hx : 0 ≤ x) (hd : 0 ≤ d) (ht : 0 < τ) :
    |1/(τ+x)-1/(τ+d)| ≤ |x-d|/τ^2 := by
  have h := add_pos_of_pos_of_nonneg ht hx
  have h' := add_pos_of_pos_of_nonneg ht hd
  rw [div_sub_div _ _ h.ne' h'.ne',one_mul,mul_one,add_sub_add_left_eq_sub,
    abs_div,abs_of_pos (mul_pos h h'),abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by nlinarith only [mul_nonneg ht.le hx,mul_nonneg ht.le hd,mul_nonneg hx hd])

theorem pilot {X : α → ℝ} (hx : Integrable X μ) (hn : ∀ x, 0 ≤ X x)
    (hd : 0 ≤ d) (ht : 0 < τ) :
    (∫ x, 1/(τ+X x) ∂μ) ≤ 1/(τ+d)+(∫ x, |X x-d| ∂μ)/τ^2 ∧
    (∫ x, τ+X x ∂μ) ≤ τ+d+(∫ x, |X x-d| ∂μ) := by
  have hi : Integrable (fun x => |X x-d|) μ := (hx.sub (integrable_const d)).abs
  have h0 : Integrable (fun x => 1/(τ+X x)) μ := by
    apply (integrable_const (1/τ)).mono'
    · have : AEMeasurable X μ := hx.aemeasurable
      exact (aemeasurable_const.div (aemeasurable_const.add this)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (div_pos one_pos (add_pos_of_pos_of_nonneg ht (hn x)))]
    exact div_le_div_of_nonneg_left zero_le_one ht (le_add_of_nonneg_right (hn x))
  constructor
  · have h1 := hi.div_const (τ^2)
    apply le_trans (integral_mono h0 ((integrable_const (1/(τ+d))).add h1) ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) h1,integral_div (τ^2)]
      simp
    intro x
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (reciprocal (hn x) hd ht))
  · have h1 : Integrable (fun x => τ+X x) μ := (integrable_const τ).add hx
    apply le_trans (integral_mono h1 ((integrable_const (τ+d)).add hi) ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi]
      simp
    intro x
    simp only [Pi.add_apply]
    linarith only [le_abs_self (X x-d)]

theorem noise {X : α → ℝ} (hx : Integrable X μ)
    (h2 : Integrable (fun i => X i^2) μ) (hz : ∫ i, X i ∂μ = 0) (s a : ℝ) :
    (∫ i, min (a^2) ((s+X i)^2) ∂μ) ≤ min (a^2) (s^2) + ∫ i, X i^2 ∂μ := by
  have h1 := hx.const_mul (2*s)
  have he : (fun i => (s+X i)^2) = (fun _ => s^2) +
      (fun i => 2*s*X i) + (fun i => X i^2) := by
    funext i
    simp only [Pi.add_apply]
    ring
  have hi : Integrable (fun i => (s+X i)^2) μ := by
    rw [he]
    exact ((integrable_const _).add h1).add h2
  have hc : Integrable (fun i => min (a^2) ((s+X i)^2)) μ :=
    (integrable_const (a^2)).inf hi
  rcases le_total (a^2) (s^2) with h|h
  · rw [min_eq_left h]
    apply le_trans (integral_mono hc (integrable_const (a^2)) (fun _ => min_le_left _ _))
    simpa using (le_add_of_nonneg_right
      (a:=a^2) (integral_nonneg (μ:=μ) (fun i => sq_nonneg (X i))))
  rw [min_eq_right h]
  apply le_trans (integral_mono hc hi (fun _ => min_le_right _ _))
  rw [he]
  rw [integral_add' ((integrable_const _).add h1) h2,
      integral_add' (integrable_const _) h1,integral_const_mul,hz]
  simp

end ModularTime.Gowdy.Sharp
