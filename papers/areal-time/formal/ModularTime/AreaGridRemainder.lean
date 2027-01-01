import ModularTime.AreaGridAttain

/-! The geometric comparison leaves an explicit positive remainder.
Here n counts the nonconstant moments and m = n+1 is the grid size. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set
set_option maxHeartbeats 1450000

def miss (m : ℕ) (t : ℝ) := 1 + cos (m*(t+π))

def weight (n : ℕ) (r : ℝ) := r^n*(1-r)/2

variable {r : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
   [IsProbabilityMeasure μ] {f : α → ℝ}

theorem miss_range (m : ℕ) (t : ℝ) : miss m t ∈ Icc (0:ℝ) 2 := by
  unfold miss
  constructor
  · linarith [neg_one_le_cos (m*(t+π))]
  · linarith [cos_le_one (m*(t+π))]

theorem miss_int (m : ℕ) (hf : Measurable f) : Integrable (fun x => miss m (f x)) μ := by
  have h : Measurable (fun x => miss m (f x)) := by unfold miss; fun_prop
  apply Integrable.of_bound h.aestronglyMeasurable 2
  filter_upwards with x
  rw [norm_eq_abs,abs_of_nonneg (miss_range _ _).1]
  exact (miss_range _ _).2

theorem block_remainder (m : ℕ) (r t : ℝ) :
    (1+r^m)^2 - ‖block m r t‖^2 * denom r t = 2*r^m*miss m t := by
  rw [block_identity,ray_pow,norm_sub_rev,← Complex.ofReal_one,rotate_gap,miss]
  ring

theorem kernel_remainder (n : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    kernel r t - minor (n+1) r t =
      r^n*(1-r)*miss (n+1) t * (4*(1+r)/((1+r^(n+1))^2*denom r t)) := by
  have hd := denom_pos ⟨hr.1.le,hr.2⟩ t
  have h0 := hr.1
  rw [kernel_eq hr,minor]
  field_simp
  have h := block_remainder (n+1) r t
  rw [pow_succ r n] at h
  simp only [pow_succ r n]
  linear_combination 2*(1+r)^2*(1-r^2)*h

theorem weight_le (n : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    minor (n+1) r t + weight n r * miss (n+1) t ≤ kernel r t := by
  have h0 := hr.1
  have h1 := hr.2
  have hd := denom_pos ⟨h0.le,h1⟩ t
  have h2 : denom r t ≤ (1+r)^2 := by
    unfold denom
    nlinarith only [mul_le_mul_of_nonneg_left (cos_le_one t) h0.le]
  have h3 : (1+r^(n+1))^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [show r^(n+1) ≤ 1 from pow_le_one₀ h0.le h1.le]) _
  have h4 : (1:ℝ)/2 ≤ 4*(1+r)/((1+r^(n+1))^2*denom r t) := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    have he := mul_le_mul h3 h2 hd.le (by norm_num)
    nlinarith only [he,mul_nonneg (sub_pos.mpr h1).le
      (show 0 ≤ 1+r by positivity)]
  rw [add_comm,← le_sub_iff_add_le,kernel_remainder n hr]
  have h5 := (miss_range (n+1) t).1
  have h6 := sub_pos.mpr h1
  unfold weight
  rw [show r^n*(1-r)/2*miss (n+1) t = r^n*(1-r)*miss (n+1) t*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem kernel_gain {n : ℕ} (hf : Measurable f) (hz : Cancels (n+1) μ f)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ j, kernel r (center (n+1) j.val) ∂uniform (n+1)) +
      weight n r * (∫ x, miss (n+1) (f x) ∂μ) ≤ ∫ x, kernel r (f x) ∂μ := by
  have e : (fun j : Fin (n+1) => kernel r (center (n+1) j.val)) =
      (fun j => minor (n+1) r (center (n+1) j.val)) :=
    funext fun j => (minor_center (Nat.succ_pos _) hr _).symm
  have hi := minor_int (μ := μ) hf hr.1.le (n+1)
  have hm := (miss_int (μ := μ) (n+1) hf).const_mul (weight n r)
  rw [e,minor_mean (measurable_of_finite _) (centered_cancel _) hr.1.le,
    ← minor_mean hf hz hr.1.le,← integral_const_mul,← integral_add hi hm]
  exact integral_mono (hi.add hm) (kernel_int hf ⟨hr.1.le,hr.2⟩)
    (fun t => weight_le n hr _)

end ModularTime.Gowdy.HistoryReader.Grid
