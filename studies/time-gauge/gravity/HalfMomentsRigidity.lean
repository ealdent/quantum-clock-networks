import HalfMomentsHankel
import HalfMomentsRepresentation

/-!
# Distinguishing a single variance from a nontrivial mixture

The second and fourth field moments suffice to detect equality in the
Gaussian fourth-moment bound. This works even if a representing
measure is not known to be unique.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open Polynomial MeasureTheory Variance
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1500000

variable {μ : Measure ℝ≥0}

theorem reduced_mixture (h : HasMoments μ) (n : ℕ) :
    reduced (mixture h) n = Complex.ofReal (∫ x : ℝ≥0, (x:ℝ)^n ∂μ) := by
  rw [← sequence_power (reduced (mixture h)) n,sequence_reduced,LinearMap.comp_apply,mixture,LinearMap.comp_apply,
    poly_unitLift,average_power]

theorem reduced_moment (a : ℝ) (n : ℕ) :
    reduced (moment a) n = ((a:ℂ)^2)^n := by
  rw [← sequence_power (reduced (moment a)) n,sequence_reduced,LinearMap.comp_apply,← poly_eval,
    poly_unitLift,eval_pow,eval_X]

theorem hankel_measure (a : ℕ → ℂ) :
    Hankel a 0 ∧ Hankel a 1 ↔
      ∃ (μ : Measure ℝ≥0), HasMoments μ ∧
        ∀ n : ℕ, a n = Complex.ofReal (∫ x : ℝ≥0, (x:ℝ)^n ∂μ) := by
  constructor
  · intro h
    obtain ⟨ℓ,⟨hi,hp,rfl⟩,_⟩ := (admissible a).mp h
    obtain ⟨μ,hμ,rfl⟩ := (representation ℓ).mp ⟨hi,hp⟩
    exact ⟨μ,hμ,reduced_mixture hμ⟩
  rintro ⟨μ,hμ,ha⟩
  have he : a = reduced (mixture hμ) :=
    funext fun n => (ha n).trans (reduced_mixture hμ n).symm
  rw [he]
  exact (mixture_invariant hμ).hankel.mp (mixture_positive hμ)

/-- The unit-test field second moment. -/
def variance (ℓ : P →ₗ[ℂ] ℂ) := (reduced ℓ 1).re

/-- One third of the fourth cumulant for the unit-test field. -/
def spread (ℓ : P →ₗ[ℂ] ℂ) := (reduced ℓ 2).re - (variance ℓ)^2

theorem variance_eq (ℓ : P →ₗ[ℂ] ℂ) : variance ℓ = (ℓ (field 1 ^ 2)).re := by
  simp [variance,reduced,pairings]

theorem spread_eq (ℓ : P →ₗ[ℂ] ℂ) :
    3*spread ℓ = (ℓ (field 1 ^ 4)).re - 3*(ℓ (field 1 ^ 2)).re^2 := by
  rw [spread,variance_eq]
  have he : reduced ℓ 2 = (↑((3:ℝ)⁻¹) : ℂ) * ℓ (field 1 ^ 4) := by
    norm_num [reduced,pairings]
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem variance_mixture (h : HasMoments μ) :
    variance (mixture h) = ∫ x : ℝ≥0, (x:ℝ) ∂μ := by
  rw [variance,reduced_mixture,Complex.ofReal_re]
  simp

theorem spread_moment (a : ℝ) : spread (moment a) = 0 := by
  rw [spread,variance,reduced_moment,reduced_moment,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re,pow_one,sub_self]

private theorem square_integral (h : HasMoments μ) [IsProbabilityMeasure μ] (m : ℝ) :
    Integrable (fun x : ℝ≥0 => ((x:ℝ)-m)^2) μ ∧
    (∫ x : ℝ≥0, ((x:ℝ)-m)^2 ∂μ) =
      (∫ x : ℝ≥0, (x:ℝ)^2 ∂μ) - 2*m*(∫ x : ℝ≥0, (x:ℝ) ∂μ) + m^2 := by
  have h1 : Integrable (fun x : ℝ≥0 => (x:ℝ)) μ := by simpa using h 1
  have h2 := h 2
  have hm := h1.const_mul (2*m)
  have hc : Integrable (fun _ : ℝ≥0 => m^2) μ := integrable_const _
  have he : (fun x : ℝ≥0 => ((x:ℝ)-m)^2) =
      (fun x : ℝ≥0 => (x:ℝ)^2 - 2*m*(x:ℝ) + m^2) := by
    funext x
    ring
  rw [he]
  refine ⟨(h2.sub hm).add hc,?_⟩
  have hs : Integrable (fun x : ℝ≥0 => (x:ℝ)^2 - 2*m*(x:ℝ)) μ := h2.sub hm
  rw [integral_add hs hc]
  simp only [integral_sub h2 hm,integral_const_mul,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem spread_mixture (h : HasMoments μ) [IsProbabilityMeasure μ] :
    spread (mixture h) = ∫ x : ℝ≥0, ((x:ℝ)-variance (mixture h))^2 ∂μ := by
  rw [(square_integral h _).2,spread,reduced_mixture,Complex.ofReal_re,variance_mixture]
  ring

theorem mixture_rigid (h : HasMoments μ) [IsProbabilityMeasure μ] (he : spread (mixture h) = 0) :
    mixture h = moment (Real.sqrt (variance (mixture h))) := by
  rw [spread_mixture] at he
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (square_integral h (variance (mixture h))).1).mp he
  apply LinearMap.ext
  intro p
  rw [mixture_apply]
  have ht : (∫ x : ℝ≥0, moment (Real.sqrt (x:ℝ)) p ∂μ) =
      ∫ _x : ℝ≥0, moment (Real.sqrt (variance (mixture h))) p ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    have hx' : (x:ℝ) = variance (mixture h) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [hx']
  rw [ht,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem rigidity {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ) (hu : ℓ 1 = 1) :
    0 ≤ variance ℓ ∧ 0 ≤ spread ℓ ∧
      (spread ℓ = 0 ↔ ℓ = moment (Real.sqrt (variance ℓ))) := by
  obtain ⟨μ,h,hμ,rfl⟩ := (states ℓ).mp ⟨hi,hp,hu⟩
  letI := hμ
  refine ⟨?_,?_,mixture_rigid h,fun he => ?_⟩
  · rw [variance_mixture]
    exact integral_nonneg (fun x => x.property)
  · rw [spread_mixture]
    exact integral_nonneg (fun _ => sq_nonneg _)
  rw [he,spread_moment]

private theorem probeAt_X (f : TorusSpace.R) : probeAt f X = field f ^ 2 := by
  simpa [pairings] using probeAt_power f 1

private theorem pair_forms {f g : TorusSpace.R} (hf : B f f = 1) (hg : B g g = 1)
    (hfg : B f g = 0) : poly (field f ^ 2 * field g ^ 2) = X^2 := by
  rw [← probeAt_X,← probeAt_X,poly_independent hf hg hfg,sq]

/-- For an orthogonal unit pair, the covariance of the squares is
exactly one third of the fourth cumulant in the unit test. -/
theorem covariance_squares {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ)
    {f g : TorusSpace.R} (hf : B f f = 1) (hg : B g g = 1) (hfg : B f g = 0) :
    ℓ (field f ^ 2 * field g ^ 2) - ℓ (field f ^ 2) * ℓ (field g ^ 2) = ↑(spread ℓ) := by
  have hreal (n : ℕ) : Complex.ofReal (reduced ℓ n).re = reduced ℓ n := by
    obtain ⟨μ,h,rfl⟩ := (representation ℓ).mp ⟨hi,hp⟩
    rw [reduced_mixture,Complex.ofReal_re]
  have hs {a : TorusSpace.R} (ha : B a a = 1) : ℓ (field a ^ 2) = reduced ℓ 1 := by
    have e := DFunLike.congr_fun hi.from_reduced (field a ^ 2)
    rw [← e,LinearMap.comp_apply,← probeAt_X,poly_probe ha]
    simpa using sequence_power (reduced ℓ) 1
  have hpair : ℓ (field f ^ 2 * field g ^ 2) = reduced ℓ 2 := by
    have e := DFunLike.congr_fun hi.from_reduced (field f ^ 2 * field g ^ 2)
    rw [← e,LinearMap.comp_apply,pair_forms hf hg hfg,sequence_power]
  rw [hpair,hs hf,hs hg,spread,variance,Complex.ofReal_sub,Complex.ofReal_pow,hreal,hreal,sq]

theorem one_pair {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (hp : Positive ℓ) (hu : ℓ 1 = 1)
    {f g : TorusSpace.R} (hf : B f f = 1) (hg : B g g = 1) (hfg : B f g = 0) :
    ℓ (field f ^ 2 * field g ^ 2) = ℓ (field f ^ 2) * ℓ (field g ^ 2) ↔
      ℓ = moment (Real.sqrt (variance ℓ)) := by
  rw [← sub_eq_zero,covariance_squares hi hp hf hg hfg,Complex.ofReal_eq_zero]
  exact (rigidity hi hp hu).2.2

/-- A positive normalized invariant counterexample to single-variance
rigidity under the Ward identity alone. Both variances are positive. -/
theorem two_scales :
    ∃ ℓ : P →ₗ[ℂ] ℂ, Invariant ℓ ∧ Positive ℓ ∧ ℓ 1 = 1 ∧
      spread ℓ = 9/4 ∧ ∀ a : ℝ, ℓ ≠ moment a := by
  let ℓ := (1/2 : ℂ) • (moment 1 + moment 2)
  have he (p : P) : ℓ p = (1/2:ℂ)*(moment 1 p + moment 2 p) := rfl
  have hr (n : ℕ) : reduced ℓ n = (1/2:ℂ)*(((1:ℂ)^2)^n + ((2:ℂ)^2)^n) := by
    have h (a : ℝ) :=
      (show (pairings n)⁻¹ * moment a (field 1 ^ (2*n)) = ((a:ℂ)^2)^n from reduced_moment a n)
    rw [reduced,he,mul_left_comm,mul_add,h,h]
    norm_num
  have hs : spread ℓ = 9/4 := by
    have h1 : reduced ℓ 1 = ↑(5/2 : ℝ) := by rw [hr]; norm_num
    have h2 : reduced ℓ 2 = ↑(17/2 : ℝ) := by rw [hr]; norm_num
    rw [spread,variance,h1,h2,Complex.ofReal_re,Complex.ofReal_re]
    norm_num
  refine ⟨ℓ,fun X p => ?_,fun p => ?_,?_,hs,fun a ha => ?_⟩
  · rw [he,moment_D,moment_D,add_zero,mul_zero]
  · rw [he,moment_sq,moment_sq]
    have hh : (1/2 : ℂ) = ↑(1/2 : ℝ) := by norm_num
    rw [hh,← Complex.ofReal_add,← Complex.ofReal_mul]
    exact ⟨rfl,mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  · rw [he,moment_one,moment_one]
    norm_num
  · rw [ha,spread_moment] at hs
    norm_num at hs

#print axioms two_scales
#print axioms hankel_measure
#print axioms spread_eq
#print axioms spread_mixture
#print axioms rigidity
#print axioms covariance_squares
#print axioms one_pair
end ADM.Quantum.HalfFock.Moments
