import ModularTime.LateFixed

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def mean (f : ℝ → ℝ) : ℝ := 2 * ∫ x in (1/2:ℝ)..1, f x
def tone (t x : ℝ) := cos (x*t)
def wave (u s : SeqR) (x : ℝ) := ∑' j, u j * tone (s j) x

@[fun_prop] theorem tone_cont (t : ℝ) : Continuous (tone t) := by unfold tone; fun_prop
theorem tone_abs (t x : ℝ) : |tone t x| ≤ 1 := abs_cos_le_one _
theorem tone_one (t : ℝ) : tone t 1 = cos t := by simp [tone]
theorem half_le : (1/2:ℝ) ≤ 1 := by norm_num

variable {f g : ℝ → ℝ} {r : ℝ} {u s : SeqR}

theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  rw [mean,intervalIntegral.integral_const,smul_eq_mul]; ring

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) : mean (fun x => c*f x) = c * mean f := by
  rw [mean,mean,intervalIntegral.integral_const_mul]; ring

theorem mean_add (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean,mean,mean, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),mul_add]

theorem mean_sub (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),mul_sub]

theorem mean_le (hf : Continuous f) (hg : Continuous g)
    (z : ∀ x ∈ Icc (1/2:ℝ) 1, f x ≤ g x) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on half_le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) z) (by norm_num)

theorem mean_abs (hf : Continuous f) (c : ℝ)
    (h : ∀ x ∈ Icc (1/2:ℝ) 1, |f x| ≤ c) : |mean f| ≤ c := by
  apply abs_le.mpr
  exact ⟨(mean_const (-c)).symm.le.trans (mean_le continuous_const hf
    (fun x u => (abs_le.mp (h x u)).1)),
    (mean_le hf (continuous_const (y := c)) fun x u =>
      (abs_le.mp (h x u)).2).trans (mean_const c).le⟩

theorem wave_le (u s : SeqR) (j : ℕ) (x : ℝ) :
    ‖u j * tone (s j) x‖ ≤ |u j| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (tone_abs _ _)

theorem wavesum (h : Summable u) (s : SeqR) (x : ℝ) :
    Summable fun j => u j * tone (s j) x :=
  h.abs.of_norm_bounded (fun j => wave_le u s j x)

theorem wave_sub (h : Summable u) {v : SeqR} (m : Summable v) (s : SeqR) (x : ℝ) :
    wave (u-v) s x = wave u s x - wave v s x := by
  rw [wave,wave,wave,← (wavesum h s x).tsum_sub (wavesum m s x)]
  simp [sub_mul]

theorem wave_bound (h : Ball u r) (s : SeqR) (x : ℝ) :
    |wave u s x| ≤ r * (5/3) := by
  rw [wave,← Real.norm_eq_abs]
  have a := (wavesum h.sum s x).norm
  exact (norm_tsum_le_tsum_norm a).trans
    ((a.tsum_le_tsum (fun j => wave_le u s j x) h.sum.abs).trans h.abs_sum)

theorem wave_cont (h : Summable u) (s : SeqR) : Continuous (wave u s) :=
  continuous_tsum (f := fun j x => u j * tone (s j) x)
    (fun _ => continuous_const.mul (tone_cont _)) h.abs (wave_le u s)

theorem wave_swap (h : Summable u) (s : SeqR) (hf : Continuous f)
    (b : ∀ x ∈ Icc (1/2:ℝ) 1, |f x| ≤ 1) :
    HasSum (fun j => u j * mean (fun x => tone (s j) x * f x))
      (mean (fun x => wave u s x * f x)) := by
  let I := Ioc (1/2:ℝ) 1
  let F := fun (j : ℕ) (x : ℝ) => u j * (tone (s j) x * f x)
  have ok (j : ℕ) : Integrable (F j) (volume.restrict I) :=
    (continuous_const.mul ((tone_cont _).mul hf)).integrableOn_Ioc
  have d : Summable fun j => ∫ x in I, ‖F j x‖ := by
    refine (h.abs.mul_left (volume.real I)).of_norm_bounded fun j => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have k := integral_mono_ae (ok j).norm (integrable_const |u j|) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      change ‖F j x‖ ≤ |u j|
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀
        (tone_abs _ _) (abs_nonneg _) (b x ⟨hx.1.le,hx.2⟩)))
    simpa [integral_const,smul_eq_mul,I,Measure.real] using k
  have z := (hasSum_integral_of_summable_integral_norm ok d).mul_left (2:ℝ)
  have fx (x : ℝ) : (∑' j, F j x) = wave u s x * f x := by
    rw [wave,← tsum_mul_right]
    simp [F,mul_assoc]
  simp_rw [fx] at z
  simp only [mean,intervalIntegral.integral_of_le half_le]
  convert z using 2
  unfold F
  rw [integral_const_mul]
  unfold I
  ring

end ModularTime.Alarm

