import ModularTime.AreaGridAverage

/-! Averaging the Poisson comparison once yields a log ratio,
and a second integration will recover squared angle. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set
set_option maxHeartbeats 1100000

def potential (r t : ℝ) := 2*(2*log (1+r) - log (denom r t))
def logKernel (r t : ℝ) := potential r t / r

variable {r B : ℝ}

theorem radial_derivative (hr : r ∈ Ico (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x => potential x t) (kernel r t) r := by
  have h0 := hr.1
  have h1 : 0 < 1+r := by positivity
  have hd := denom_pos hr t
  have ha : HasDerivAt (fun x : ℝ => 1+x) 1 r := (hasDerivAt_id' r).const_add 1
  have hb : HasDerivAt (fun x => denom x t) (2*cos t+2*r) r := by
    convert (((hasDerivAt_id' r).const_mul 2).mul_const (cos t)).const_add 1 |>.add
      (hasDerivAt_pow 2 r) using 1
    norm_num
  unfold potential
  convert (((ha.log h1.ne').const_mul 2).sub (hb.log hd.ne')).const_mul 2 using 1
  unfold kernel
  field_simp
  unfold denom
  ring

theorem potential_formula (hr : r ∈ Ico (0:ℝ) 1) (t : ℝ) :
    (∫ s in Ioc 0 r, kernel s t) = potential r t := by
  have ht (s) (hs : s ∈ Icc (0:ℝ) r) : s ∈ Ico (0:ℝ) 1 :=
    ⟨hs.1,hs.2.trans_lt hr.2⟩
  have hc : ContinuousOn (fun s => kernel s t) (Icc 0 r) := by
    unfold kernel
    apply ContinuousOn.div
    · fun_prop
    · unfold denom; fun_prop
    · intro s hs
      exact (mul_pos (by linarith [hs.1] : 0 < 1+s) (denom_pos (ht s hs) _)).ne'
  rw [primitive (g := fun s => potential s t) hr.1
    (fun s hs => radial_derivative (ht s hs) t) hc]
  simp [potential,denom]

theorem log_range (hr : r ∈ Ioc (0:ℝ) B) (hB : B < 1) (t : ℝ) :
    |logKernel r t| ≤ 8/(1-B)^2 := by
  have h0 := hr.1
  rw [logKernel,← potential_formula ⟨h0.le,hr.2.trans_lt hB⟩,
    abs_div,abs_of_pos h0,div_le_iff₀ h0,mul_comm]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc 0 r)) (f := fun s => kernel s t) (C := 8/(1-B)^2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have he := kernel_range ⟨hs.1.le,hs.2.trans hr.2⟩ hB t
      rw [norm_eq_abs,abs_of_nonneg he.1]
      exact he.2)
  simpa [norm_eq_abs,volume_real_Ioc,max_eq_left h0.le,mul_comm] using h

theorem log_meas : Measurable (Function.uncurry logKernel) := by
  unfold Function.uncurry logKernel potential denom
  fun_prop

theorem log_minimum {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (hz : Cancels m μ f) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ j, logKernel r (center m j.val) ∂uniform m) ≤ ∫ x, logKernel r (f x) ∂μ := by
  have hi : r ∈ Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hm : Measurable (Function.uncurry kernel) :=
    kernel_meas _ _ measurable_fst measurable_snd
  have hc (s) (hs : s ∈ Ioc (0:ℝ) r) (t) : |kernel s t| ≤ 8/(1-r)^2 := by
    have h := kernel_range ⟨hs.1.le,hs.2⟩ hr.2 t
    rw [abs_of_nonneg h.1]; exact h.2
  have h := integrate_grid (m := m) hf hm hc
    (fun s hs => kernel_minimum hf hz ⟨hs.1,hs.2.trans_lt hr.2⟩)
  simp_rw [potential_formula hi] at h
  unfold logKernel
  rw [integral_div,integral_div]
  exact div_le_div_of_nonneg_right h hi.1

end ModularTime.Gowdy.HistoryReader.Grid
