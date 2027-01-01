import ModularTime.AreaGridTurn

/-! Pass to the boundary only on the finite comparison law. The
unknown law may live on the real line and include atoms at odd π. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set Filter Finset
open scoped Topology
set_option maxHeartbeats 950000

variable {B t : ℝ}

theorem arc_bound (t : ℝ) : arccos (cos t) ≤ |t| := by
  rcases le_total |t| π with h|h
  · rw [← cos_abs t, arccos_cos (abs_nonneg _) h]
  exact (arccos_le_pi _).trans h

theorem integral_arc (B t : ℝ) :
    integralLog B t = integralLog B (arccos (cos t)) := by
  simp only [integralLog,logKernel,potential,denom,cos_arccos (neg_one_le_cos t) (cos_le_one t)]

theorem integral_bound (hB : B ∈ Ico (0:ℝ) 1) (t : ℝ) :
    integralLog B t ≤ t^2 := by
  rw [integral_arc]
  exact (integral_turn_bound hB ⟨arccos_nonneg _,arccos_le_pi _⟩).trans
    ((pow_le_pow_left₀ (arccos_nonneg _) (arc_bound t) 2).trans_eq (sq_abs t))

theorem integral_limit (ht : |t| < π) :
    Tendsto (fun B => integralLog B t) (𝓝[<] (1:ℝ)) (𝓝 (t^2)) := by
  have he : (fun B => integralLog B t) = (fun B => integralLog B |t|) := by
    simp only [integralLog,logKernel,potential,denom,cos_abs]
  rw [he,← sq_abs t]
  exact turn_limit ⟨abs_nonneg _,ht⟩

theorem grid_limit (m : ℕ) [NeZero m] :
    Tendsto (fun B => ∫ j, integralLog B (center m j.val) ∂uniform m)
      (𝓝[<] (1:ℝ)) (𝓝 (variance m)) := by
  rw [← center_variance m]
  simp only [uniform,integral_smul_measure,integral_count,smul_eq_mul]
  exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => integral_limit (center_mem j.isLt))

variable {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

theorem integral_finite (hf : Measurable f) (hB : B < 1) :
    Integrable (fun x => integralLog B (f x)) μ :=
  (kernel_product hf log_meas (fun _ hr => log_range hr hB)).integral_prod_right

theorem integral_minimum (hf : Measurable f) (hz : Cancels m μ f) (hB : B < 1) :
    (∫ j, integralLog B (center m j.val) ∂uniform m) ≤
      ∫ x, integralLog B (f x) ∂μ :=
  integrate_grid hf log_meas (fun _ hr => log_range hr hB)
    (fun _ hr => log_minimum hf hz ⟨hr.1,hr.2.trans_lt hB⟩)

theorem second_moment (hf : Measurable f) (hs : Integrable (fun x => f x ^ 2) μ)
    (hz : Cancels m μ f) :
    variance m ≤ ∫ x, f x ^ 2 ∂μ := by
  apply le_of_tendsto (grid_limit m)
  filter_upwards [positive_radius] with B hB
  exact (integral_minimum hf hz hB.2).trans
    (integral_mono (integral_finite hf hB.2) hs
      (fun x => integral_bound ⟨hB.1.le,hB.2⟩ (f x)))

theorem conditional_price (P : Fiber α) (hz : Cancels m P.μ P.f) :
    4 * √(variance m) ≤ P.energy := by
  letI := P.probability
  have h := Real.sqrt_le_sqrt ((second_moment P.phase P.moment.1 hz).trans P.moment.2)
  rw [Real.sqrt_sq (by linarith only [P.energy_nonneg])] at h
  linarith only [h]

end ModularTime.Gowdy.HistoryReader.Grid
