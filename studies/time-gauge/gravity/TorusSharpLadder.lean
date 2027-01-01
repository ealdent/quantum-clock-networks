import TorusSharpLadderCoeff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The position transform sends creation plus annihilation to multiplication by t

The Fourier test differentiates the product of a position state with the vacuum.
Its first moment is integrable for every L² state, so there is no prior domain
assumption on the unbounded position multiplier.
-/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory Filter AntiWick
open ADM.Gowdy.Weyl (phase phase_cont phase_norm phase_star fourier_zero)
open scoped Real InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

private theorem coord_gauss_mem :
    MemLp (fun t : ℝ => (t : ℂ) * (gauss t : ℂ)) 2 volume := by
  have hc : Continuous (fun t : ℝ => (t : ℂ) * (gauss t : ℂ)) := by
    unfold gauss
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (by norm_num : (-1 : ℝ) < 2)
  apply (hi.const_mul ((Real.sqrt (Real.sqrt (2*π)))⁻¹ ^ 2)).congr
  filter_upwards with t
  simp only [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [gauss, mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -(t^2)/4 + -(t^2)/4 = -(1/2) * t^2 by ring]
  ring

private def tested (v : Position) (t : ℝ) : ℂ := (gauss t : ℂ) * v t

private theorem tested_int (v : Position) : Integrable (tested v) := by
  have hg : MemLp (fun t => (gauss t : ℂ)) 2 volume :=
    (ket_mem 0).ae_eq (Eventually.of_forall ket_zero)
  exact hg.integrable_mul (Lp.memLp v)

private theorem coord_tested_int (v : Position) :
    Integrable (fun t : ℝ => (t : ℂ) * tested v t) := by
  simpa only [Pi.mul_def, mul_assoc, tested] using coord_gauss_mem.integrable_mul (Lp.memLp v)

private theorem vector_fourier (v : Fock Unit) (p : ℝ) :
    ⟪vector ((↑(-p) : ℂ) * Complex.I), v⟫_ℂ =
      ∫ t, phase (p*t) * tested (transform v) t := by
  rw [← transform.inner_map_map, transform_vector, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_ae ((↑(-p) : ℂ) * Complex.I)] with t ht
  rw [ht, ket_modulation, RCLike.inner_apply']
  change star (_ * _) * _ = _
  rw [star_mul, phase_star, neg_mul, neg_neg, show star (gauss t : ℂ) = (gauss t : ℂ) by simp,
    mul_comm (gauss t : ℂ), mul_assoc]
  rfl

private theorem phase_int {g : ℝ → ℂ} (hg : Integrable g) (p : ℝ) :
    Integrable (fun t => phase (p*t) * g t) :=
  hg.bdd_mul (phase_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    ⟨1, fun _ => (phase_norm _).le⟩

private theorem fourier_deriv {g : ℝ → ℂ} (hg : Integrable g)
    (hx : Integrable (fun t : ℝ => (t : ℂ) * g t)) (p : ℝ) :
    HasDerivAt (fun q : ℝ => ∫ t, phase (q*t) * g t)
      (Complex.I * ∫ t, phase (p*t) * ((t : ℂ) * g t)) p := by
  have hd (t q : ℝ) : HasDerivAt (fun s : ℝ => phase (s*t) * g t)
      (Complex.I * (phase (q*t) * ((t : ℂ) * g t))) q := by
    apply ((((hasDerivAt_id' q).mul_const t).ofReal_comp.mul_const Complex.I).cexp.mul_const
      (g t)).congr_deriv
    simp only [phase, one_mul]
    ring
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (x₀ := p)
    (F := fun q t : ℝ => phase (q*t) * g t)
    (F' := fun q t : ℝ => Complex.I * (phase (q*t) * ((t : ℂ) * g t)))
    (bound := fun t : ℝ => ‖(t : ℂ) * g t‖) zero_lt_one
    (Eventually.of_forall fun q => (phase_int hg q).aestronglyMeasurable) (phase_int hg p)
    ((phase_int hx p).const_mul Complex.I).aestronglyMeasurable
    ?_ hx.norm (Eventually.of_forall fun t q _ => hd t q)).2
  exact Eventually.of_forall fun t q _ => by simp only [norm_mul, Complex.norm_I, phase_norm,
    one_mul, le_refl]

/-- A weak derivative along the imaginary coherent line identifies the position multiplier. -/
theorem transform_of_vector_deriv (v w : Fock Unit)
    (h : ∀ p : ℝ, HasDerivAt (fun q : ℝ => ⟪vector ((↑(-q) : ℂ) * Complex.I), v⟫_ℂ)
      (Complex.I * ⟪vector ((↑(-p) : ℂ) * Complex.I), w⟫_ℂ) p) :
    ⇑(transform w) =ᵐ[volume] fun t => (t : ℂ) * transform v t := by
  have hw := tested_int (transform w)
  have hx := coord_tested_int (transform v)
  have hz (p : ℝ) : (∫ t, phase (p*t) *
      (tested (transform w) t - (t : ℂ) * tested (transform v) t)) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (phase_int hw p) (phase_int hx p), sub_eq_zero]
    have hd := h p
    simp_rw [vector_fourier] at hd
    exact mul_left_cancel₀ Complex.I_ne_zero
      (hd.unique (fourier_deriv (tested_int (transform v)) hx p))
  filter_upwards [fourier_zero (hw.sub hx) hz] with t ht
  change (gauss t : ℂ) * transform w t - (t : ℂ) * ((gauss t : ℂ) * transform v t) = 0 at ht
  rw [mul_left_comm (t : ℂ)] at ht
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (gauss_pos t).ne') (sub_eq_zero.mp ht)

/-- The unbounded position coordinate on every normalized number state. -/
theorem transform_number (n : ℕ) :
    ⇑(transform (ladder n)) =ᵐ[volume] fun t => (t : ℂ) * transform (number n) t :=
  transform_of_vector_deriv (number n) (ladder n) (vector_number_deriv n)

#print axioms transform_of_vector_deriv
#print axioms transform_number

end ADM.Quantum.Sharp
