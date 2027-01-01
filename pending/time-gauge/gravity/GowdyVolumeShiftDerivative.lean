import GowdyVolumeShiftBase

/-! # The strong derivative of a translated Fourier transform

For x(k) = k z(k) the derivative of the multiplier at each k has
constant norm ‖x(k)‖. The mean value estimate supplies the same bound
on every secant. This controls strong differentiation in momentum space
before the bounded Fourier operator is applied. -/

noncomputable section
namespace ADM.Gowdy.VolumeShift
open History ArealFree ArealFourier MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def orbit (k : ℝ) (z : E) (r : ℝ) := Weyl.phase (r*k) • z

private theorem orbit_deriv {z x : E} {k : ℝ} (h : (k:ℂ) • z = x) (r : ℝ) :
    HasDerivAt (orbit k z) (Complex.I • orbit k x r) r := by
  have hc : HasDerivAt (fun t => Weyl.phase (t*k))
      (Weyl.phase (r*k) * ((k:ℂ) * Complex.I)) r := by
    simpa only [Weyl.phase,one_mul] using
      (((((hasDerivAt_id' r).mul_const k).ofReal_comp).mul_const Complex.I).cexp)
  refine (hc.smul_const z).congr_deriv ?_
  rw [orbit,← h,smul_smul,smul_smul]
  congr 1
  ring

private theorem orbit_norm (k : ℝ) (x : E) (s : ℝ) :
    ‖Complex.I • orbit k x s‖ = ‖x‖ := by
  rw [orbit,norm_smul,Complex.norm_I,one_mul,norm_smul,Weyl.phase_norm,one_mul]

private theorem orbit_bound {z x : E} {k : ℝ} (h : (k:ℂ) • z = x) (s t : ℝ) :
    ‖slope (orbit k z) s t‖ ≤ ‖x‖ := by
  have he : ‖orbit k z t - orbit k z s‖ ≤ ‖x‖ * ‖t-s‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (orbit_deriv h u).hasDerivWithinAt)
      (fun u _ => (orbit_norm k x u).le) (mem_univ s) (mem_univ t)
  by_cases ht : t = s
  · simp [ht]
  rw [slope_def_module,norm_smul,norm_inv]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖t-s‖⁻¹)).trans_eq
    (by rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht)),mul_one])

private theorem boost_ae (z : Kin E) (r : ℝ) :
    ⇑(W 0 r z) =ᵐ[volume] fun k => orbit k (z k) r := by
  simpa only [zero_div,sub_zero,orbit] using W_ae 0 r z

theorem boost_derivative {x z : Kin E} (h : ∀ᵐ k : ℝ, (k:ℂ) • z k = x k) (s : ℝ) :
    HasDerivAt (fun r => W 0 r z) (Complex.I • W 0 s x) s := by
  refine strong_derivative (boost_ae z) ?_ ?_
  · filter_upwards [h,Lp.coeFn_smul Complex.I (W 0 s x),boost_ae x s] with k hk hc hw
    rw [hc,Pi.smul_apply,hw]
    exact orbit_deriv hk s
  intro t
  filter_upwards [h,Lp.coeFn_smul Complex.I (W 0 s x),boost_ae x s] with k hk hc hw
  rw [hc,Pi.smul_apply,hw,orbit_norm]
  exact orbit_bound hk s t

variable [CompleteSpace E]

theorem shift_fourier (z : Kin E) (r : ℝ) :
    shift r (fourier z) = fourier (W 0 r z) := by
  rw [fourier_W,neg_zero,W_shift]

theorem derivative_at {x z : Kin E} (h : ∀ᵐ k : ℝ, (k:ℂ) • z k = x k) (s : ℝ) :
    HasDerivAt (fun r => shift r (fourier z)) (Complex.I • shift s (fourier x)) s := by
  simp_rw [shift_fourier]
  have ht := fourier.continuous.continuousAt.tendsto.comp
    (hasDerivAt_iff_tendsto_slope.mp (boost_derivative h s))
  rw [hasDerivAt_iff_tendsto_slope,← map_smul]
  refine ht.congr fun r => ?_
  simp only [Function.comp_apply,slope_def_module,← Complex.coe_smul (r-s)⁻¹,map_smul,map_sub]

theorem derivative {x z : Kin E} (h : ∀ᵐ k : ℝ, (k:ℂ) • z k = x k) :
    HasDerivAt (fun r : ℝ => shift r (fourier z)) (Complex.I • fourier x) 0 := by
  simpa only [shift_zero] using derivative_at h 0

#print axioms boost_derivative
#print axioms shift_fourier
#print axioms derivative_at
#print axioms derivative

end ADM.Gowdy.VolumeShift
