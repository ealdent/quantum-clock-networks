import ClockFlow.ProperTime

/-! Exact deficit of the sum of the durations on a broken path. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

open Real Finset

theorem dur_pos (u v : ℝ) : 0 ≤ duration u v := sqrt_nonneg _

theorem cross (ha : 0 ≤ u) (hb : 0 ≤ v) (hc : 0 ≤ x) (hd : 0 ≤ y) :
    (duration u y-duration x v)^2 = u*y+x*v-2*duration u v*duration x y := by
  have k : duration u y * duration x v = duration u v * duration x y := by
    unfold duration
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
    ring_nf
  rw [sub_sq, mul_assoc (2:ℝ), k]
  unfold duration
  rw [sq_sqrt (by positivity),
    sq_sqrt (by positivity),← mul_assoc]
  ring

variable {ι : Type*} {s : Finset ι} {a b : ι → ℝ}

theorem deficit (h : ∀ i ∈ s, 0 ≤ a i) (k : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, ∑ j ∈ s, (duration (a i) (b j)-duration (a j) (b i))^2) =
    2 * (duration (∑ i ∈ s, a i) (∑ i ∈ s, b i)^2 -
      (∑ i ∈ s, duration (a i) (b i))^2) := by
  trans ∑ i ∈ s, ∑ j ∈ s,
    (a i*b j+a j*b i-2*duration (a i) (b i)*duration (a j) (b j))
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      cross (h i hi) (k i hi) (h j hj) (k j hj)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [duration,sq_sqrt (mul_nonneg (sum_nonneg h) (sum_nonneg k))]
  ring

theorem broken (h : ∀ i ∈ s, 0 ≤ a i) (k : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, duration (a i) (b i)) ≤ duration (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  apply le_of_sq_le_sq _ (dur_pos _ _)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [← deficit h k]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem aligned (h : ∀ i ∈ s, 0 ≤ a i) (k : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, duration (a i) (b i)) = duration (∑ i ∈ s, a i) (∑ i ∈ s, b i) ↔
    ∀ i ∈ s, ∀ j ∈ s, a i*b j=a j*b i := by
  rw [← sq_eq_sq₀ (sum_nonneg (fun _ _ => dur_pos _ _)) (dur_pos _ _),
    eq_comm,← sub_eq_zero,← mul_eq_zero_iff_left (by norm_num : (2:ℝ) ≠ 0),← deficit h k,
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [sq_eq_zero_iff,sub_eq_zero,duration,duration,sqrt_inj (mul_nonneg (h i hi) (k j hj))
    (mul_nonneg (h j hj) (k i hi))]

end ClockFlow.Wedge
