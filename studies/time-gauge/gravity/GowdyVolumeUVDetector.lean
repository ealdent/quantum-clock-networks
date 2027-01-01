import GowdyVolumeFlow

/-! # Sharp volume measurements from a scalar vacuum amplitude

The vacuum projection commutes with Fourier transport and with any measurable
position event. The orthogonal component of the outgoing state can therefore
only increase the mass of that event. No momentum support restriction is needed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVDetector
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae tensor_norm)
open scoped InnerProductSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : E} {f : Weyl.H} {x : Kin E} {d ε : ℝ} {S : Set ℝ}

private def proj (Ω : E) : E →L[ℂ] E := (innerSL ℂ Ω).smulRight Ω

private theorem proj_apply (Ω y : E) : proj Ω y = ⟪Ω,y⟫_ℂ • Ω := rfl

private theorem proj_le (hΩ : ‖Ω‖ = 1) (y : Kin E) : ‖Lift (proj Ω) y‖ ≤ ‖y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lift_ae (proj Ω) y] with k hk
  rw [hk, proj_apply, norm_smul, hΩ, mul_one]
  simpa only [hΩ,one_mul] using norm_inner_le_norm (𝕜 := ℂ) Ω (y k)

private theorem proj_error (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖) :
    ‖Lift (proj Ω) x - ArealFree.W 0 d (tensor f Ω)‖ ≤ ε := by
  have he : ‖Lift (proj Ω) x - ArealFree.W 0 d (tensor f Ω)‖ ≤ ‖ε • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h, Lp.coeFn_sub (Lift (proj Ω) x) (ArealFree.W 0 d (tensor f Ω)),
      lift_ae (proj Ω) x, ArealFree.W_ae 0 d (tensor f Ω), tensor_ae f Ω, Lp.coeFn_smul ε f]
      with k hk hs hp hw ht hscale
    rw [hs, Pi.sub_apply, hp, proj_apply, hw, zero_div, sub_zero, mul_comm d k, ht, smul_smul,
      ← sub_smul, norm_smul, hΩ, mul_one, hscale, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hε]
    exact hk
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, hf, mul_one] at he

private theorem event_partition (hS : MeasurableSet S) (y : Kin E) :
    ‖event hS y‖ ^ 2 + ‖event hS.compl y‖ ^ 2 = ‖y‖ ^ 2 := by
  have he := measure_add_measure_compl (μ := law y) hS
  rw [law_apply hS, law_apply hS.compl, law_univ,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp he

variable [CompleteSpace E]

/-- A sharp amplitude bound, including for an unnormalized output. -/
theorem amplitude (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖)
    (hS : MeasurableSet S) :
    ‖event hS (shift d (fourier (tensor f Ω)))‖ ≤ ‖event hS (fourier x)‖ + ε := by
  rw [VolumeShift.shift_fourier]
  let z := ArealFree.W 0 d (tensor f Ω)
  let y := Lift (proj Ω) x
  have hd : ‖event hS (fourier z) - event hS (fourier y)‖ ≤ ε := by
    rw [← map_sub, ← map_sub]
    refine (event_le hS _).trans ?_
    rw [fourier.norm_map, norm_sub_rev]
    exact proj_error hΩ hf hε h
  have hb : ‖event hS (fourier y)‖ ≤ ‖event hS (fourier x)‖ := by
    unfold y
    rw [← lift_fourier, ← lift_event]
    exact proj_le hΩ _
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (event hS (fourier y))).trans (add_le_add hd hb)

/-- Any measurable event has at least its predicted mass up to twice the amplitude error. -/
theorem lower_event (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖)
    (hS : MeasurableSet S) :
    ‖event hS (shift d (fourier (tensor f Ω)))‖ ^ 2 ≤ ‖event hS (fourier x)‖ ^ 2 + 2*ε := by
  let y := event hS (shift d (fourier (tensor f Ω)))
  let z := event hS (fourier x)
  have hy : ‖y‖ ≤ 1 := by
    refine (event_le hS _).trans ?_
    rw [LinearIsometryEquiv.norm_map, fourier.norm_map, tensor_norm, hf, hΩ, one_mul]
  have hb : ‖y‖ ≤ ‖z‖ + ε := amplitude hΩ hf hε h hS
  change ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + 2*ε
  nlinarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg y),
    mul_le_of_le_one_left hε hy, sq_nonneg (‖y‖ - ‖z‖)]

/-- A linear phase in momentum translates the ideal threshold by `d`. -/
theorem lower (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖)
    (c : ℝ) :
    ‖left (c-d) (fourier (tensor f Ω))‖ ^ 2 ≤ ‖left c (fourier x)‖ ^ 2 + 2*ε := by
  have hl : ‖left c (shift d (fourier (tensor f Ω)))‖ ^ 2 ≤ ‖left c (fourier x)‖ ^ 2 + 2*ε :=
    lower_event hΩ hf hε h measurableSet_Iic
  rwa [left_shift, LinearIsometryEquiv.norm_map] at hl

/-- For a normalized output the complement gives the reverse bound on every event. -/
theorem compare_event (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hx : ‖x‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖)
    (hS : MeasurableSet S) :
    |‖event hS (fourier x)‖ ^ 2 - ‖event hS (shift d (fourier (tensor f Ω)))‖ ^ 2| ≤ 2*ε := by
  have ha := event_partition hS (shift d (fourier (tensor f Ω)))
  have hb := event_partition hS (fourier x)
  rw [LinearIsometryEquiv.norm_map, fourier.norm_map, tensor_norm, hf, hΩ, one_mul] at ha
  rw [fourier.norm_map, hx] at hb
  exact abs_le.mpr ⟨by linarith only [lower_event hΩ hf hε h hS],
    by linarith only [ha,hb,lower_event hΩ hf hε h hS.compl]⟩

theorem compare_left (hΩ : ‖Ω‖ = 1) (hf : ‖f‖ = 1) (hx : ‖x‖ = 1) (hε : 0 ≤ ε)
    (h : ∀ᵐ k : ℝ, ‖⟪Ω,x k⟫_ℂ - Weyl.phase (k*d) * f k‖ ≤ ε * ‖f k‖)
    (c : ℝ) :
    |‖left c (fourier x)‖ ^ 2 - ‖left (c-d) (fourier (tensor f Ω))‖ ^ 2| ≤ 2*ε := by
  have hc : |‖left c (fourier x)‖ ^ 2 - ‖left c (shift d (fourier (tensor f Ω)))‖ ^ 2| ≤ 2*ε :=
    compare_event hΩ hf hx hε h measurableSet_Iic
  rwa [left_shift, LinearIsometryEquiv.norm_map] at hc

#print axioms amplitude
#print axioms lower_event
#print axioms lower
#print axioms compare_event
#print axioms compare_left
end ADM.Gowdy.VolumeUVDetector
