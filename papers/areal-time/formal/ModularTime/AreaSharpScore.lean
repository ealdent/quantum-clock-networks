import ModularTime.AreaCutoff

/-! Retain the unit coefficient of the excitation term. The projection
Q is now only onto the local circular level |1,1>, with four units of
excess per unit probability. On the untruncated input, the measured
observable may have infinite second moment. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open Real Finset Pair
set_option maxHeartbeats 800000

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : ℝ} {a e : I → ℝ}

theorem transition (M : Blocks I H) (P : H) (ha : ∀ i, 0 ≤ a i) (hp : ‖P‖ ≤ 1)
    (hQ : ∀ i, 4*‖M.Q i P‖^2 ≤ e i) :
    ‖∑ i, a i • M.B i P‖ ≤ √(∑ i, a i^2) + ∑ i, a i * √(e i) := by
  let z := ∑ i, a i * ‖M.Q i P‖
  have hz : 0 ≤ z := sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _)
  have hb : ‖∑ i, a i • M.B i (M.Q i P)‖ ≤ z := by
    apply le_trans (norm_sum_le _ _)
    apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_left (M.small _ _) (ha i)
  have hc : ‖∑ i, a i • M.created i P‖ ≤ √(∑ i, a i^2)+z := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (M.created_sum_le univ a P (fun i _ => ha i) hp)
    rw [add_sq,Real.sq_sqrt (sum_nonneg (s:=univ) fun i _ => sq_nonneg (a i))]
    exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _
  have he : 2*z ≤ ∑ i, a i*√(e i) := by
    unfold z
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by
      rw [mul_pow]; linarith only [hQ i])) (ha i)
  have hl : (∑ i, a i • M.B i P) =
      (∑ i, a i • M.created i P) + ∑ i, a i • M.B i (M.Q i P) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Blocks.created,← smul_add,← map_add,sub_add_cancel]
  rw [hl]
  apply le_trans (norm_add_le _ _)
  linarith only [hc,hb,he]

/-- The second-moment coefficient can differ from the one controlling
the excited rows. K is the expected weighted number of those rows. -/
theorem sharp_clip (M : Blocks I H) (P T : H) {y K t : ℝ}
    (hJ : 0 < J) (ha : ∀ i, 0 ≤ a i) (hp : ‖P‖ ≤ 1)
    (hQ : ∀ i, 4*‖M.Q i P‖^2 ≤ e i) (ht : J*t^2 ≤ K)
    (hT : ‖T‖^2 ≤ 3*J*K)
    (hy : |y| ≤ ‖(∑ i, a i • M.B i P)+T‖ + J*t) :
    |y| ≤ √(∑ i, a i^2) + (∑ i, a i * √(e i)) + (1+√3)*√(J*K) := by
  have hu : J*t ≤ √(J*K) :=
    Real.le_sqrt_of_sq_le (by linarith only [mul_le_mul_of_nonneg_left ht hJ.le])
  have hv : ‖T‖ ≤ √3 * √(J*K) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact Real.le_sqrt_of_sq_le (by linarith only [hT])
  have h := hy.trans (add_le_add_right (norm_add_le _ _) _)
  linarith only [h,transition M P ha hp hQ,hu,hv]

theorem add_pointer (J : ℝ) (x z : ℝ) : capped J (x+z) ≤ capped J x + |z| := by
  unfold capped
  rcases le_total J |x| with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (abs_add_le _ _)

end ModularTime.Gowdy.Meter
