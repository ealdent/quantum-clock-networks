import ModularTime.AreaGridSupport

/-! The missing sine moments matter for uniqueness. With complex
cancellations every atom of an extremizer has probability 1/m. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Filter Set Finset
set_option maxHeartbeats 950000

variable {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

theorem shifted_mean (hf : Measurable f) (hz : Separated m μ f) (c : ℝ) :
    (∫ x, ∑ k ∈ range m, rotate (f x-c)^k ∂μ) = 1 := by
  have h (x : α) (k : ℕ) : rotate (f x-c)^k = rotate (k*f x)*rotate (-(k*c)) := by
    rw [rotate_nat,mul_sub,sub_eq_add_neg,rotate_add]
  simp_rw [h]
  rw [integral_finset_sum _ (fun k _ =>
    (harmonic_int (μ := μ) hf k).mul_const (rotate (-(k*c))))]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos m))]
  · simp [rotate]
  intro k hk hk0
  rw [integral_mul_const,hz k (Nat.pos_of_ne_zero hk0) (mem_range.mp hk),zero_mul]

theorem uniform_atom (hf : Measurable f) (hz : Separated m μ f)
    (hi : Integrable (fun x => f x ^ 2) μ) (he : (∫ x, f x ^ 2 ∂μ) ≤ variance m)
    {j : ℕ} (hj : j < m) :
    μ.real {x | f x = center m j} = 1/(m:ℝ) := by
  let A := {x | f x = center m j}
  have hm : MeasurableSet A := measurableSet_eq_fun hf measurable_const
  have h : (fun x => ∑ k ∈ range m, rotate (f x-center m j)^k) =ᵐ[μ]
      A.indicator (fun _ => (m:ℂ)) := by
    filter_upwards [root_support hf (hz.cancels hf) hi he] with x hx
    rw [root_weight hj hx.1 hx.2]
    simp only [indicator,A,mem_setOf_eq]
  have ha := shifted_mean hf hz (center m j)
  rw [integral_congr_ae h,integral_indicator_const _ hm,Complex.real_smul] at ha
  have hb := congrArg Complex.re ha
  rw [Complex.re_ofReal_mul,Complex.natCast_re,Complex.one_re] at hb
  exact (eq_div_iff (by exact_mod_cast NeZero.ne m : (m:ℝ) ≠ 0)).mpr hb

theorem atom_rigidity (hm : 2 ≤ m) (P : Fiber α) (hz : Separated m P.μ P.f)
    (he : P.energy ≤ 4 * √(variance m)) {j : ℕ} (hj : j < m) :
    P.μ.real {x | P.f x = center m j} = 1/(m:ℝ) := by
  letI := P.probability
  refine uniform_atom P.phase hz P.moment.1 (P.moment.2.trans ?_) hj
  exact (pow_le_pow_left₀ (by linarith only [P.energy_nonneg])
    (show P.energy/4 ≤ √(variance m) by linarith only [he]) 2).trans_eq
      (sq_sqrt (variance_pos hm).le)

end ModularTime.Gowdy.HistoryReader.Grid
