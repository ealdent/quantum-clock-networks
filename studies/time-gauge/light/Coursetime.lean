import Lightclock
import Lawstands
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/- **How well the matter keeps to Schrödinger's equation.** On every course of the light there is the exact law of the matter in this classical light. The state of the matter that is found is compared with the state that this law makes of the first one. The mean square of the difference is at most `(g t) ^ 2` after the time `t`, over all courses together (`near`). Here `g ^ 2` is the sum of the squares of the strengths of single quanta. -/
namespace Coursetime
open MeasureTheory Filter Topology OneTime Inlight Courses ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **A disturbed solution stays near the exact one.** The function `y` obeys the equation of the law `M`, with a rest `ρ`. Then it leaves the exact solution at most by the integral of the size of the rest. -/
theorem slip {U₀ M : ℝ → V ≃ₗᵢ[ℂ] V} {K : ℝ → V →L[ℂ] V} (h : Evolves U₀ M K) (start : ∀ v, U₀ 0 v = v) {y ρ : ℝ → V} (hy : ∀ s, HasDerivAt (fun s => (U₀ s).symm (y s)) (-Complex.I • (U₀ s).symm (K s (y s) + ρ s)) s)
    {t : ℝ} (t0 : 0 ≤ t) (i : IntervalIntegrable (fun s => ‖ρ s‖) volume 0 t) : ‖y t - M t (y 0)‖ ≤ ∫ s in (0 : ℝ)..t, ‖ρ s‖ := by
  set D := y t - M t (y 0) with hD
  set w := (M t).symm D with hw
  set φ : ℝ → ℂ := fun s => ⟪(U₀ s).symm (M s w), (U₀ s).symm (y s)⟫_ℂ with hφ
  have flat : ∀ s, φ s = ⟪M s w, y s⟫_ℂ := fun s => LinearIsometryEquiv.inner_map_map _ _ _
  have d : ∀ s, HasDerivAt φ (-Complex.I * ⟪M s w, ρ s⟫_ℂ) s := fun s => by
    refine ((h.moves w s).inner ℂ (hy s)).congr_deriv ?_
    have k : ⟪K s (M s w), y s⟫_ℂ = ⟪M s w, K s (y s)⟫_ℂ := by rw [← adjoint_inner_right, h.sym]
    rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, inner_add_right, k, map_neg, Complex.conj_I]
    ring
  have size : ∀ s, ‖-Complex.I * ⟪M s w, ρ s⟫_ℂ‖ ≤ ‖D‖ * ‖ρ s‖ := fun s => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map, hw, LinearIsometryEquiv.norm_map]
  have m : AEStronglyMeasurable (fun s => -Complex.I * ⟪M s w, ρ s⟫_ℂ) (volume.restrict (Set.uIoc 0 t)) := by
    have e : (fun s => -Complex.I * ⟪M s w, ρ s⟫_ℂ) = deriv φ := funext fun s => (d s).deriv.symm
    rw [e]
    exact (measurable_deriv φ).aestronglyMeasurable
  have i' : IntervalIntegrable (fun s => -Complex.I * ⟪M s w, ρ s⟫_ℂ) volume 0 t := (i.const_mul ‖D‖).mono_fun' m (Eventually.of_forall size)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) i'
  have ends : φ t - φ 0 = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    have z : ⟪M 0 w, y 0⟫_ℂ = ⟪D, M t (y 0)⟫_ℂ := by
      rw [h.start, start, hw, ← LinearIsometryEquiv.inner_map_map (M t), LinearIsometryEquiv.apply_symm_apply]
    rw [flat, flat, z, hw, LinearIsometryEquiv.apply_symm_apply, ← inner_sub_right, ← hD, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have b : ‖D‖ ^ 2 ≤ ‖D‖ * ∫ s in (0 : ℝ)..t, ‖ρ s‖ := by
    have n := intervalIntegral.norm_integral_le_of_norm_le t0 (Eventually.of_forall fun s _ => size s) (i.const_mul ‖D‖)
    rw [ftc, ends, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), intervalIntegral.integral_const_mul] at n
    exact n
  by_cases z : ‖D‖ = 0
  · rw [z]
    exact intervalIntegral.integral_nonneg t0 fun s _ => norm_nonneg _
  · have p : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    rw [sq] at b
    exact le_of_mul_le_mul_left b p


/-- The square of a mean over a time is at most the mean of the squares. -/
theorem square_mean {u : ℝ → ℝ} {t : ℝ} (t0 : 0 ≤ t) (i1 : IntegrableOn u (Set.Ioc 0 t)) (i2 : IntegrableOn (fun s => u s ^ 2) (Set.Ioc 0 t)) : (∫ s in Set.Ioc 0 t, u s) ^ 2 ≤ t * ∫ s in Set.Ioc 0 t, u s ^ 2 := by
  set m := ∫ s in Set.Ioc 0 t, u s with hm
  set q := ∫ s in Set.Ioc 0 t, u s ^ 2 with hq
  rcases eq_or_lt_of_le t0 with rfl | p
  · have e : m = 0 := by rw [hm, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
    rw [e]
    simp
  have k : ∫ s in Set.Ioc 0 t, (t * u s - m) ^ 2 = t ^ 2 * q - 2 * t * m * m + t * m ^ 2 := by
    have e : ∀ s, (t * u s - m) ^ 2 = t ^ 2 * u s ^ 2 - 2 * t * m * u s + m ^ 2 := fun s => by ring
    simp only [e]
    have j1 : IntegrableOn (fun s => 2 * t * m * u s) (Set.Ioc 0 t) := i1.const_mul _
    have j2 : IntegrableOn (fun s => t ^ 2 * u s ^ 2) (Set.Ioc 0 t) := i2.const_mul _
    have j3 : IntegrableOn (fun s => t ^ 2 * u s ^ 2 - 2 * t * m * u s) (Set.Ioc 0 t) := j2.sub j1
    rw [integral_add j3 (integrable_const _), integral_sub j2 j1, integral_const_mul, integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t0, smul_eq_mul]
  have n : 0 ≤ ∫ s in Set.Ioc 0 t, (t * u s - m) ^ 2 := integral_nonneg fun s => sq_nonneg _
  rw [k] at n
  have n2 : 0 ≤ t * (t * q - m ^ 2) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right n2 p]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → V ≃ₗᵢ[ℂ] V} {F : Ω → V →L[ℂ] V} {x r : Ω → V} {E g : ℝ}

/-- The rest along the courses, over a time and over all courses, has a finite mean square. -/
theorem rest_along [SFinite μ] (h : Course μ τ R F x r E g) (jm : Measurable fun p : ℝ × Ω => τ p.1 p.2) (t : ℝ) :
    Integrable (fun p : ℝ × Ω => ‖r (τ p.1 p.2)‖ ^ 2) ((volume.restrict (Set.Ioc 0 t)).prod μ) := by
  have k : MeasurePreserving (fun p : ℝ × Ω => (p.1, τ p.1 p.2)) ((volume.restrict (Set.Ioc 0 t)).prod μ) ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
    (MeasurePreserving.id _).skew_product jm (ae_of_all _ fun s => (h.keeps s).map_eq)
  have i : Integrable (fun p : ℝ × Ω => ‖r p.2‖ ^ 2) ((volume.restrict (Set.Ioc 0 t)).prod μ) := h.small.norm.integrable_sq.comp_snd _
  exact k.integrable_comp_of_integrable i

/-- **The matter keeps to Schrödinger's equation in the classical light.** `M z` is the exact law of the matter in the classical light that begins at `z`. After the time `t` the state that is found has a distance from the state of this law whose square is at most `b z`. The integral of `b` over all courses is at most `(g t) ^ 2`. -/
theorem near [SFinite μ] (h : Course μ τ R F x r E g) (jm : Measurable fun p : ℝ × Ω => τ p.1 p.2) (start : ∀ v, R 0 v = v) {M : Ω → ℝ → V ≃ₗᵢ[ℂ] V} (hM : ∀ z, Evolves R (M z) fun t => F (τ t z)) {t : ℝ} (t0 : 0 ≤ t) :
    ∃ b : Ω → ℝ, Integrable b μ ∧ (∀ᵐ z ∂μ, ‖along τ x E z t - M z t (x z)‖ ^ 2 ≤ b z) ∧ ∫ z, b z ∂μ ≤ (g * t) ^ 2 := by
  have i := rest_along h jm t
  refine ⟨fun z => t * ∫ s in Set.Ioc 0 t, ‖r (τ s z)‖ ^ 2, i.integral_prod_right.const_mul t, ?_, ?_⟩
  · filter_upwards [i.prod_left_ae] with z hz
    have hz' : IntegrableOn (fun s => ‖r (τ s z)‖ ^ 2) (Set.Ioc 0 t) := hz
    have i1 : IntegrableOn (fun s => ‖r (τ s z)‖) (Set.Ioc 0 t) := by
      have m : AEStronglyMeasurable (fun s => ‖r (τ s z)‖) (volume.restrict (Set.Ioc 0 t)) := by
        have e : (fun s => ‖r (τ s z)‖) = fun s => √(‖r (τ s z)‖ ^ 2) := funext fun s => (Real.sqrt_sq (norm_nonneg _)).symm
        rw [e]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hz'.1
      refine (hz'.add (integrable_const (1 : ℝ))).mono' m (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖r (τ s z)‖ - 1), norm_nonneg (r (τ s z))]
    have turned1 : ∀ s, ‖turn (-E * s) • r (τ s z)‖ = ‖r (τ s z)‖ := fun s => by rw [norm_smul, turn_norm, one_mul]
    have a := slip (hM z) start (h.moves z) t0 (by simp only [turned1]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t0).mpr i1)
    have x0 : along τ x E z 0 = x z := by rw [along, h.start, mul_zero]; simp [turn]
    rw [x0] at a
    simp only [turned1] at a
    rw [intervalIntegral.integral_of_le t0] at a
    exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (square_mean t0 i1 hz')
  · have s : ∀ s, ∫ z, ‖r (τ s z)‖ ^ 2 ∂μ = ∫ z, ‖r z‖ ^ 2 ∂μ := fun s => by
      have k := integral_map (h.keeps s).measurable.aemeasurable (f := fun z => ‖r z‖ ^ 2) (by rw [(h.keeps s).map_eq]; exact h.small.norm.integrable_sq.1)
      rw [(h.keeps s).map_eq] at k
      exact k.symm
    rw [integral_const_mul, integral_integral_swap (f := fun z s => ‖r (τ s z)‖ ^ 2) i.swap]
    simp only [s]
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t0, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h.rest (mul_nonneg t0 t0)]

#print axioms slip
#print axioms square_mean
#print axioms rest_along
#print axioms near
end Coursetime
