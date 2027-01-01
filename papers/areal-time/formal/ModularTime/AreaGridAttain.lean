import ModularTime.AreaGridLimit

/-! Exact threshold under all the complex moment equations. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1050000

variable {m : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f : α → ℝ}

def Separated (m : ℕ) (μ : Measure α) (f : α → ℝ) :=
  ∀ k : ℕ, 0 < k → k < m → (∫ x, rotate (k*f x) ∂μ) = 0

theorem harmonic_int [IsProbabilityMeasure μ] (hf : Measurable f) (k : ℕ) :
    Integrable (fun x => rotate (k*f x)) μ := by
  have h : Measurable (fun x => rotate (k*f x)) := by unfold rotate; fun_prop
  apply Integrable.of_bound h.aestronglyMeasurable 1
  filter_upwards with x
  exact (rotate_norm _).le

theorem Separated.cancels [IsProbabilityMeasure μ] (hz : Separated m μ f)
    (hf : Measurable f) : Cancels m μ f := by
  intro k h hk
  have he := integral_re (harmonic_int (μ := μ) hf k)
  rw [hz k h hk] at he
  simpa [RCLike.re_to_complex,rotate_re] using he

theorem price [NeZero m] (P : Fiber α) (hz : Separated m P.μ P.f) :
    4 * √(variance m) ≤ P.energy := by
  letI := P.probability
  exact conditional_price P (hz.cancels P.phase)

theorem center_separated (m : ℕ) : Separated m (uniform m) (fun j => center m j.val) := by
  intro k h hk
  rw [uniform,integral_smul_measure,integral_count,
    Fin.sum_univ_eq_sum_range (fun j => rotate (k * center m j)),grid_fourier h hk,smul_zero]

theorem variance_pos (hm : 2 ≤ m) : 0 < variance m := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : 1 < (m:ℝ)^2 := by nlinarith
  have hb : 0 < 1 - 1/(m:ℝ)^2 :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < (m:ℝ)^2)).mpr ha)
  unfold variance
  positivity

def candidate (m : ℕ) [NeZero m] (hm : 2 ≤ m) : Fiber (Fin m) where
  μ := uniform m
  probability := inferInstance
  X := 2 * √(variance m)
  Y j := 2 * center m j.val ^ 2 / √(variance m)
  f j := center m j.val
  g _ := 1
  nonneg := by positivity
  pos _ := by positivity
  cost := Integrable.of_finite
  phase := measurable_of_finite _
  density := measurable_const
  bound _ := (norm_one).le
  geometry j := by
    have hp := sqrt_pos.mpr (variance_pos hm)
    apply le_of_eq
    field_simp
    ring

theorem candidate_cost [NeZero m] (hm : 2 ≤ m) :
    (candidate m hm).energy = 4 * √(variance m) := by
  have hp := sqrt_pos.mpr (variance_pos hm)
  simp only [Fiber.energy,candidate,integral_div,integral_const_mul,center_variance m]
  field_simp
  nlinarith only [Real.sq_sqrt (variance_pos hm).le]

theorem threshold [NeZero m] (hm : 2 ≤ m) (e : ℝ) :
    (∃ P : Fiber (Fin m), P.before = 1 ∧ Separated m P.μ P.f ∧ P.energy ≤ e) ↔
      4 * √(variance m) ≤ e := by
  constructor
  · rintro ⟨P,_,hz,hp⟩
    exact (price P hz).trans hp
  intro h
  refine ⟨candidate m hm,?_,center_separated m,(candidate_cost hm).trans_le h⟩
  simp [Fiber.before,candidate]

end ModularTime.Gowdy.HistoryReader.Grid
