import ModularTime.AreaClockPilot

/-! Converting pointwise lower bounds on normalized heat into the
integral of the reciprocal distance to the endpoint. The test state
may change both with bandwidth n and with shift index i. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open MeasureTheory Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1400000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem heat_liminf (d : α → ℝ≥0∞) (hd : Measurable d)
    (a B : ℕ → ℝ≥0∞) (ha : Tendsto a atTop (𝓝 0))
    (H : ℕ → ℕ → α → ℝ≥0∞)
    (hm : ∀ i n, AEMeasurable (H i n) μ)
    (hl : ∀ i, ∀ᵐ x ∂μ, (d x+a i)⁻¹ ≤ liminf (fun n => H i n x) atTop)
    (hu : ∀ i n, (∫⁻ x, H i n x ∂μ) ≤ B n) :
    (∫⁻ x, (d x)⁻¹ ∂μ) ≤ liminf B atTop := by
  let F := fun i x => (d x+a i)⁻¹
  have ht (x : α) : Tendsto (fun i => F i x) atTop (𝓝 (d x)⁻¹) := by
    apply ENNReal.tendsto_inv_iff.mpr
    simpa only [add_zero] using ha.const_add (d x)
  have h (i : ℕ) : (∫⁻ x, F i x ∂μ) ≤ liminf B atTop :=
    (lintegral_mono_ae (hl i)).trans
      ((lintegral_liminf_le' (hm i)).trans (liminf_le_liminf (Eventually.of_forall (hu i))))
  have hf (i : ℕ) : Measurable (F i) := (hd.add measurable_const).inv
  have he (x : α) : (d x)⁻¹ = liminf (fun i => F i x) atTop := (ht x).liminf_eq.symm
  simp_rw [he]
  apply (lintegral_liminf_le hf).trans
  simpa only [liminf_const] using liminf_le_liminf (f:=(atTop : Filter ℕ)) (Eventually.of_forall h)

/-- A state-independent share pays the vacuum load. The remainder
of the cost can use a worst-case pilot multiplier and the mean
occupation at high frequencies, even with correlated outcomes. -/
theorem heat_joint {I J : Type*} [Fintype I] [Fintype J]
    (p b : I → ℝ) (a : J → ℝ) (e : I → J → ℝ)
    {x m : ℝ} (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, b i ≤ m)
    (ha : ∀ j, 0 ≤ a j) (hs : ∑ j, a j = 1)
    (he : ∀ i j, 0 ≤ e i j) (h : ∀ j, ∑ i, p i*e i j ≤ x) (hm : 0 ≤ m) :
    ∑ i, p i*b i*(∑ j, a j*(1+e i j)) ≤ (∑ i, p i*b i)+m*x := by
  simp only [mul_add,mul_one,Finset.sum_add_distrib,hs]
  apply add_le_add_left
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have upper (j : J) : ∑ i, p i*b i*(a j*e i j) ≤ a j * (m*x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j) hm) (ha j))
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) (hp i))
      (mul_nonneg (ha j) (he i j))).trans_eq (by ring)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => upper j)).trans_eq (by
    rw [← Finset.sum_mul,hs,one_mul])

end ModularTime.Gowdy.Sharp
