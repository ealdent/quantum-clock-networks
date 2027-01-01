import ClockFlow.InfiniteSchedule

/-! The square root of a finite sum of squared errors. The number of
branches will grow without limit, but no infinite sum is needed. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {D : Type*} [Fintype D] {f k g : D → ℝ} {x y : ℝ}

def total (f : D → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)
theorem total_nn (f : D → ℝ) : 0 ≤ total f := Real.sqrt_nonneg _

theorem total_sq (f : D → ℝ) : total f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (f i)))

theorem total_mono (h : ∀ i, 0 ≤ f i) (p : ∀ i, f i ≤ g i) : total f ≤ total g := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h i) (p i) _

theorem cs (f k : D → ℝ) : ∑ i, f i * k i ≤ total f * total k := by
  have j := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f k
  rw [← total_sq,← total_sq,← mul_pow] at j
  exact le_of_sq_le_sq j (mul_nonneg (total_nn _) (total_nn _))

theorem total_tri (h : ∀ i, 0 ≤ f i) (p : ∀ i, f i ≤ g i + k i) :
    total f ≤ total g + total k := by
  apply (total_mono h p).trans
  apply le_of_sq_le_sq _ (add_nonneg (total_nn _) (total_nn _))
  rw [total_sq,add_sq,total_sq,total_sq]
  simp_rw [add_sq,Finset.sum_add_distrib,mul_assoc (2:ℝ),← Finset.mul_sum]
  linarith [cs g k]

theorem total_mul (j : 0 ≤ x) (f : D → ℝ) : total (fun i => x*f i) = x * total f := by
  rw [← sq_eq_sq₀ (total_nn _) (mul_nonneg j (total_nn _)),total_sq,mul_pow,total_sq]
  simp_rw [mul_pow,Finset.mul_sum]

theorem total_const (j : 0 ≤ x) : total (fun _ : D => x) =
    Real.sqrt (Fintype.card D) * x := by
  simp [total,Real.sqrt_mul,Real.sqrt_sq j]

theorem total_zero (D : Type*) [Fintype D] : total (fun _ : D => 0) = 0 := by
  simp [total]

end ClockFlow.Control
