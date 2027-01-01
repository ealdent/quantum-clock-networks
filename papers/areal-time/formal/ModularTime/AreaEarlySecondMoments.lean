import ModularTime.AreaEarlyMomentTransfer

/-! Exact second moments of both positive weights. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 950000

def second (f : ℝ → ℝ) (x : ℝ) := x^2*f x

theorem bessel_second : IntegrableOn (second bessel) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), second bessel x) = π/2 := by
  have h : Tendsto (fun x => x*kernel x) atTop (𝓝 0) := by simpa using kernel_decay 1
  rw [← kernel_mass.2]
  apply transfer_mass kernel_mass.1 (fun _ _ => kernel_cont.continuousAt)
    (fun x _ => mul_nonneg (sq_nonneg x) (bessel_nonneg x))
    (H:=fun x => x*kernel x) (zero_mul _) (continuous_id.mul kernel_cont).continuousWithinAt h
  intro x hx
  convert (hasDerivAt_id' x).mul (kernel_deriv hx) using 1
  ring

theorem weighted_bessel {x : ℝ} (hx : 0 < x) :
    x^3*bessel x ≤ x^2*kernel x := by
  have hb : bessel x ≤ ∫ t in Ioi (0:ℝ), first x t :=
    integral_mono (beam_int hx) (convert_ray hx).1
      (fun t => le_mul_of_one_le_left (exp_pos _).le (one_le_cosh t))
  rw [← (convert_ray hx).2,pow_succ,mul_assoc]
  gcongr

theorem kernel_second : IntegrableOn (second kernel) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), second kernel x) = 3*(π/2) := by
  let H := fun x => x^3*bessel x
  have hz : H 0 = 0 := by simp [H]
  have hb {l : Filter ℝ} (hp : ∀ᶠ x in l, 0 < x)
      (ht : Tendsto (second kernel) l (𝓝 0)) : Tendsto H l (𝓝 0) := by
    apply squeeze_zero' _ _ ht
    · filter_upwards [hp] with x hx
      exact mul_nonneg (by positivity) (bessel_nonneg x)
    exact hp.mono fun _ hx => weighted_bessel hx
  have ha : ContinuousWithinAt H (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    rw [hz]
    apply hb self_mem_nhdsWithin
    have hc : Continuous (second kernel) := (continuous_id.pow 2).mul kernel_cont
    simpa only [show second kernel 0 = 0 by simp [second]] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hi := bessel_second.1.const_mul (3:ℝ)
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => 3*second bessel t) x :=
    continuousAt_const.mul ((continuousAt_id.pow 2).mul (bessel_deriv hx).continuousAt)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt H (3*second bessel x-second kernel x) x := by
    convert ((hasDerivAt_id' x).fun_pow 3).mul (bessel_deriv hx) using 1
    unfold second
    field_simp
    ring
  have ht := transfer_mass hi hc (f:=second kernel) (fun x _ =>
    mul_nonneg (sq_nonneg x) (kernel_pos _).le) hz ha
    (hb (eventually_gt_atTop (0:ℝ)) (kernel_decay 2)) hd
  rw [integral_const_mul,bessel_second.2] at ht
  exact ht

end ModularTime.Gowdy.Early
