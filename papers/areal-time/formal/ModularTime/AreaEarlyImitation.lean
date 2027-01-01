import ModularTime.AreaEarlyCrossCost

/-! Cost of imitating a later scale on every observable doublet.
The gain choices put the two measured covariances on one axis. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1450000

theorem axis_quadratic {a b : ℝ} (hb : 0 ≤ b) (hle : b ≤ a) :
    (axis a).loss (axis b) ≤ a^2 := by
  rw [axis_gap]
  linarith only [width_sq a,width_sq b,sq_nonneg (width a-width b),
    mul_le_mul_of_nonneg_left hle hb,sq_nonneg b]

theorem axis_ratio {a b : ℝ} (hb : 0 ≤ b) (hle : b ≤ a) :
    (axis a).loss (axis b) ≤ 2*width a/width b := by
  have ha := hb.trans hle
  have hp := width_pos b
  have h : width a*b ≤ a*width b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,width_sq,width_sq]
    linarith only [pow_le_pow_left₀ hb hle 2]
  rw [le_div_iff₀ hp,axis_gap]
  linarith only [mul_le_mul_of_nonneg_right h hb,hp,
    congrArg (fun z => width a * z) (width_sq b)]

theorem raw_sum {t : ℝ} (ht : 0 < t) (N : ℕ) :
    t * (∑ j ∈ Finset.range N, raw ((↑j+1)*t)^2) ≤ costMass := by
  let f := fun x => raw x^2
  have hm : Measurable f :=
    ((continuous_iff_continuousAt.mpr (fun u => (response_deriv u).continuousAt)).measurable.comp
      measurable_log).pow_const (2:ℕ)
  have h (x : ℝ) (hx : 0 < x) : 0 ≤ stair f t N x ∧ stair f t N x ≤ f x := by
    by_cases h : x ≤ (N:ℝ)*t
    · rw [stair,indicator_of_mem (mem_Iic.mpr h)]
      have he := (node_near ht hx).1
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (raw_pos _).le
        (raw_mono hx (hx.trans_le he) he) 2⟩
    rw [stair,indicator_of_notMem (mt mem_Iic.mp h)]
    exact ⟨le_rfl,sq_nonneg _⟩
  have hi : IntegrableOn (stair f t N) (Ioi 0) := by
    apply raw_square.mono' (stair_meas hm t N).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [norm_eq_abs,abs_of_nonneg (h x hx).1]
    exact (h x hx).2
  change sample f t N ≤ costMass
  rw [← stair_int ht]
  apply integral_mono_ae hi raw_square
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact (h x hx).2

theorem imitate {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) (N : ℕ) :
    ∑ j ∈ Finset.range N, (axis (raw ((↑j+1)*t))).loss (axis (raw ((↑j+1)*s))) ≤
      costMass/t := by
  rw [le_div_iff₀ ht,mul_comm]
  apply le_trans _ (raw_sum ht N)
  apply mul_le_mul_of_nonneg_left _ ht.le
  have hs' := ht.trans_le hs
  refine Finset.sum_le_sum fun j _ => axis_quadratic (raw_pos _).le ?_
  exact raw_mono (show 0 < ((j:ℝ)+1)*t by positivity)
    (show 0 < ((j:ℝ)+1)*s by positivity) (by gcongr)

end ModularTime.Gowdy.Early
