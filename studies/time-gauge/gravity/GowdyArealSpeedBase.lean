import GowdyArealCovariantLaw
import GowdyArealCovariantPOVM

/-! # The nonnegative first moment of the two energy channels

The two integrations are iterated. This uses the same nested L² representatives
as the clock and avoids selecting point values jointly in energy and scale.
The extended-valued definition also applies to infinite mean energy.
-/
noncomputable section
namespace ADM.Gowdy.ArealSpeed
open History MeasureTheory Set Filter Real ArealFree ArealCovariant ArealNested
open ArealReadout (position position_ae)
open ArealFourier (fourier fourier_shift_ae)
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 820000
set_option maxRecDepth 2800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The energy carried by a single fibre in the energy representation. -/
def fibre (y : Kin E) : ℝ≥0∞ := ∫⁻ k : ℝ, ENNReal.ofReal (|k| * ‖y k‖^2)

/-- Integrate a single channel over log scale. -/
def energy (y : Packet E) : ℝ≥0∞ := ∫⁻ l : ℝ, fibre (y l)

/-- Mean clock energy, including both momentum signs. -/
def mean (x : Packet E) : ℝ≥0∞ := energy (channel true x) + energy (channel false x)

/-- An input of bandwidth K has no amplitude outside [0,K] on either sheet. -/
def Band (K : ℝ) (x : Packet E) : Prop :=
  ∀ σ, ∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Icc 0 K → channel σ x l k = 0

theorem norm_lintegral (y : Kin E) :
    ENNReal.ofReal (‖y‖^2) = ∫⁻ k : ℝ, ENNReal.ofReal (‖y k‖^2) := by
  rw [ArealSum.norm_sq_integral]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp y).1).mp (Lp.memLp y))
    (ae_of_all _ fun _ => sq_nonneg _)

theorem fibre_bound {K : ℝ} (hK : 0 ≤ K) {y : Kin E}
    (hy : ∀ᵐ k : ℝ, k ∉ Icc 0 K → y k = 0) :
    fibre y ≤ ENNReal.ofReal K * ENNReal.ofReal (‖y‖^2) := by
  rw [norm_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hy] with k hk
  rw [← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : k ∈ Icc 0 K
  · rw [abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
  simp [hk h]

theorem energy_bound {K : ℝ} (hK : 0 ≤ K) {y : Packet E}
    (hy : ∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Icc 0 K → y l k = 0) :
    energy y ≤ ENNReal.ofReal K * ENNReal.ofReal (‖y‖^2) := by
  rw [norm_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hy.mono fun _ h => fibre_bound hK h)

theorem mean_bound {K : ℝ} (hK : 0 ≤ K) {x : Packet E} (hx : ‖x‖ = 1)
    (hb : Band K x) : mean x ≤ ENNReal.ofReal K := by
  refine (add_le_add (energy_bound hK (hb true)) (energy_bound hK (hb false))).trans_eq ?_
  rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), channel_norm, hx,
    one_pow, ENNReal.ofReal_one, mul_one]

theorem band_one {K : ℝ} {x : Packet E} (hz : channel false x = 0)
    (hb : ∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Icc 0 K → channel true x l k = 0) : Band K x := by
  rintro (_|_)
  · rw [hz]
    filter_upwards [Lp.coeFn_zero (Kin E) 2 (volume : Measure ℝ)] with l hl
    change (0 : Packet E) l = (0 : Kin E) at hl
    rw [hl]
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk
    exact fun _ => hk
  exact hb

theorem phase_sq (t : ℝ) : ‖Weyl.phase t - 1‖^2 ≤ 2 * |t| := by
  have hre : (Weyl.phase t).re = Real.cos t := by simp [Weyl.phase, Complex.exp_re]
  have hform : ‖Weyl.phase t - 1‖^2 = 2 - 2 * Real.cos t := by
    have hi := Weyl.phase_norm t
    have hm := congrArg (fun x : ℝ => x^2) hi
    change ‖Weyl.phase t‖^2 = (1:ℝ)^2 at hm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, ← hre]
    nlinarith only [hm]
  rw [hform]
  by_cases h : |t| ≤ 2
  · have hs : |t|^2 ≤ 2 * |t| := by nlinarith [abs_nonneg t]
    rw [sq_abs] at hs
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  linarith [Real.neg_one_le_cos t]

theorem phase_cost (d k : ℝ) (v : E) :
    ‖Weyl.phase (-d*k) • v - v‖^2 ≤ 2 * |d| * (|k| * ‖v‖^2) := by
  have h : Weyl.phase (-d*k) • v - v = (Weyl.phase (-d*k) - 1) • v := by
    rw [sub_smul,one_smul]
  rw [h,norm_smul,mul_pow]
  have hp := phase_sq (-d*k)
  rw [abs_mul,abs_neg] at hp
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (by ring)

variable [CompleteSpace E]

theorem fibre_speed (d : ℝ) (y : Kin E) :
    ENNReal.ofReal (‖shift d (fourier.symm y) - fourier.symm y‖^2) ≤
      ENNReal.ofReal (2*|d|) * fibre y := by
  have ht := fourier_shift_ae d (fourier.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at ht
  rw [← LinearIsometryEquiv.norm_map fourier, map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_lintegral, fibre, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_sub (fourier (shift d (fourier.symm y))) y,ht] with k hk hh
  rw [hk,Pi.sub_apply,hh,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*|d|)]
  exact ENNReal.ofReal_le_ofReal (phase_cost d k (y k))

/-- Shift the time amplitude in every scale fibre, without evolving the radiation. -/
def slide (d : ℝ) : Op (Packet E) := lift (shift d)

theorem energy_speed (d : ℝ) (y : Packet E) :
    ENNReal.ofReal (‖slide d (position y) - position y‖^2) ≤
      ENNReal.ofReal (2*|d|) * energy y := by
  rw [norm_lintegral, energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_sub (slide d (position y)) (position y),
    lift_ae (shift d) (position y), position_ae y] with l hu hv hw
  rw [hu,Pi.sub_apply,slide,hv,hw]
  exact fibre_speed d (y l)

theorem mean_speed (d : ℝ) (x : Packet E) :
    ENNReal.ofReal (‖slide d (dial true x) - dial true x‖^2 +
      ‖slide d (dial false x) - dial false x‖^2) ≤ ENNReal.ofReal (2*|d|) * mean x := by
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),mean,mul_add]
  exact add_le_add (energy_speed d (channel true x)) (energy_speed d (channel false x))

#print axioms fibre
#print axioms energy
#print axioms mean
#print axioms Band
#print axioms norm_lintegral
#print axioms fibre_bound
#print axioms energy_bound
#print axioms mean_bound
#print axioms band_one
#print axioms phase_sq
#print axioms phase_cost
#print axioms fibre_speed
#print axioms slide
#print axioms energy_speed
#print axioms mean_speed

end ADM.Gowdy.ArealSpeed
