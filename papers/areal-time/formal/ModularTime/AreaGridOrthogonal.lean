import ModularTime.AreaGridRay

/-! Orthogonality fixes the average square of a finite geometric sum.
Only the cosine parts of the first m-1 moments are needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real Finset MeasureTheory Set
set_option maxHeartbeats 950000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m i j : ℕ} {r : ℝ} {f : α → ℝ}

def Cancels (m : ℕ) (μ : Measure α) (f : α → ℝ) :=
  ∀ k : ℕ, 0 < k → k < m → (∫ x, cos (k*f x) ∂μ) = 0

theorem cross_int (hf : Measurable f) (hr : 0 ≤ r) (i j : ℕ) :
    Integrable (fun t => cross i j r (f t)) μ := by
  have h0 (a b : ℕ) (hab : b ≤ a) :
      Integrable (fun t => cross a b r (f t)) μ := by
    simp_rw [cross_eval hab hr]
    apply Integrable.const_mul
    refine Integrable.of_bound ?_ 1 ?_
    · exact (show Measurable (fun t => cos ((a-b:ℕ)*(f t+π))) by fun_prop).aestronglyMeasurable
    filter_upwards with t
    rw [norm_eq_abs]
    exact abs_cos_le_one _
  rcases le_total j i with h|h
  · exact h0 i j h
  simp_rw [cross_symm i j]
  exact h0 j i h

omit [IsProbabilityMeasure μ] in
theorem cross_vanish (hz : Cancels m μ f) (hr : 0 ≤ r) (hi : i < m) (h : j < i) :
    (∫ x, cross i j r (f x) ∂μ) = 0 := by
  simp_rw [cross_eval h.le hr, mul_add (↑(i-j:ℕ) : ℝ) (f _) π,cos_add_nat_mul_pi]
  rw [integral_const_mul,integral_const_mul,hz _ (by omega) (by omega),mul_zero,mul_zero]

theorem cross_mean (hz : Cancels m μ f) (hr : 0 ≤ r) (hi : i < m) (hj : j < m) :
    (∫ x, cross i j r (f x) ∂μ) = if i = j then (r^j)^2 else 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp_rw [cross_symm i j]
    rw [if_neg h.ne,cross_vanish hz hr hj h]
  · simp [cross_eval (le_refl i) hr]
  rw [if_neg h.ne',cross_vanish hz hr hi h]

theorem block_int (hf : Measurable f) (hr : 0 ≤ r) (m : ℕ) :
    Integrable (fun t => ‖block m r (f t)‖^2) μ := by
  simp_rw [block_square]
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => cross_int hf hr i j

theorem block_mean (hf : Measurable f) (hz : Cancels m μ f) (hr : 0 ≤ r) :
    (∫ x, ‖block m r (f x)‖^2 ∂μ) = ∑ i ∈ range m, (r^i)^2 := by
  simp_rw [block_square]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => cross_int hf hr i j))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _ => cross_int hf hr i j)]
  calc
    _ = ∑ j ∈ range m, if i = j then (r^j)^2 else 0 :=
      sum_congr rfl fun j hj => cross_mean hz hr (mem_range.mp hi) (mem_range.mp hj)
    _ = _ := by rw [sum_ite_eq,if_pos hi]

end ModularTime.Gowdy.HistoryReader.Grid
