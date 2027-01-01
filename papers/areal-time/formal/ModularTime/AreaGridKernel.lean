import ModularTime.AreaGridCenter

/-! A nonnegative rescaling of the Poisson kernel, with its value at
zero angle subtracted. The expectation is minimized by the centered grid. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1450000

def kernel (r t : ℝ) := 4*(1-r)*(1-cos t)/((1+r)*denom r t)

def minor (m : ℕ) (r t : ℝ) :=
  (2*(1-r^2)/r) * (‖block m r t‖^2/(1+r^m)^2 - 1/(1+r)^2)

variable {m : ℕ} {r s : ℝ}

theorem kernel_range (hr : r ∈ Icc (0:ℝ) s) (hs : s < 1) (t : ℝ) :
    kernel r t ∈ Icc (0:ℝ) (8/(1-s)^2) := by
  have h0 := hr.1
  have h1 := hr.2.trans_lt hs
  have hc := sub_nonneg.mpr (cos_le_one t)
  have hd := denom_pos ⟨hr.1,h1⟩ t
  have hm := sub_pos.mpr h1
  have h2 : 4*(1-r)*(1-cos t) ≤ 8 := by
    nlinarith only [neg_one_le_cos t,mul_nonneg h0 hc]
  have hl : (1-s)^2 ≤ (1+r)*denom r t :=
    calc
      _ ≤ (1-r)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hs.le)
        (sub_le_sub_left hr.2 _) _
      _ ≤ _ := (denom_lower h0 _).trans (le_mul_of_one_le_left hd.le
        (le_add_of_nonneg_right h0))
  unfold kernel
  exact ⟨by positivity,div_le_div₀ (by norm_num) h2 (sq_pos_of_pos (sub_pos.mpr hs)) hl⟩

theorem kernel_meas {β : Type*} [MeasurableSpace β] (f g : β → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => kernel (f x) (g x)) := by
  unfold kernel denom
  fun_prop

theorem kernel_eq (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    kernel r t = (2*(1-r^2)/r) * (1/denom r t - 1/(1+r)^2) := by
  have h0 := hr.1
  have hd := denom_pos ⟨hr.1.le,hr.2⟩ t
  unfold kernel
  field_simp
  unfold denom
  ring

theorem minor_le (m : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    minor m r t ≤ kernel r t := by
  rw [kernel_eq hr,minor]
  have h0 := hr.1
  have h1 : 0 ≤ 1-r^2 := by nlinarith [hr.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_right
  exact (div_le_div_iff₀ (by positivity) (denom_pos ⟨hr.1.le,hr.2⟩ t)).mpr
    (by rw [one_mul]; exact block_le m h0.le t)

theorem minor_center (hm : 0 < m) (hr : r ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    minor m r (center m j) = kernel r (center m j) := by
  rw [kernel_eq hr,minor]
  have h0 := hr.1
  have he : ‖block m r (center m j)‖^2/(1+r^m)^2 = 1/denom r (center m j) :=
    (div_eq_div_iff (by positivity) (denom_pos ⟨hr.1.le,hr.2⟩ _).ne').mpr
      (by rw [one_mul];exact block_center hm hr.1.le j)
  rw [he]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ}

theorem kernel_int (hf : Measurable f) (hr : r ∈ Ico (0:ℝ) 1) :
    Integrable (fun t => kernel r (f t)) μ := by
  have hm : Measurable (fun t => kernel r (f t)) := by unfold kernel denom; fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (8/(1-r)^2)
  filter_upwards with t
  have h := kernel_range ⟨hr.1,le_rfl⟩ hr.2 (f t)
  rw [norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem minor_int (hf : Measurable f) (hr : 0 ≤ r) (m : ℕ) :
    Integrable (fun t => minor m r (f t)) μ :=
  (((block_int hf hr m).div_const _).sub (integrable_const _)).const_mul _

theorem minor_mean (hf : Measurable f) (hz : Cancels m μ f) (hr : 0 ≤ r) :
    (∫ t, minor m r (f t) ∂μ) = (2*(1-r^2)/r) *
      ((∑ i ∈ range m, (r^i)^2)/(1+r^m)^2 - 1/(1+r)^2) := by
  unfold minor
  rw [integral_const_mul,integral_sub ((block_int hf hr m).div_const _) (integrable_const _),
    integral_div,block_mean hf hz hr]
  simp

theorem kernel_minimum [NeZero m] (hf : Measurable f) (hz : Cancels m μ f)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ j, kernel r (center m j.val) ∂uniform m) ≤ ∫ x, kernel r (f x) ∂μ := by
  have e : (fun j : Fin m => kernel r (center m j.val)) =
      (fun j => minor m r (center m j.val)) :=
    funext fun j => (minor_center (NeZero.pos m) hr _).symm
  rw [e,minor_mean (measurable_of_finite _) (centered_cancel m) hr.1.le,
    ← minor_mean hf hz hr.1.le]
  exact integral_mono (minor_int hf hr.1.le _) (kernel_int hf ⟨hr.1.le,hr.2⟩)
    (fun t => minor_le _ hr _)

end ModularTime.Gowdy.HistoryReader.Grid
