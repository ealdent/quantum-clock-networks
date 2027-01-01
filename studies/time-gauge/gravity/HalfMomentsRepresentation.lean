import HalfMomentsStieltjes
import HalfMomentsMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Invariant positive functionals are Gaussian variance mixtures

Every invariant positive algebraic functional on the cylinder polynomial
space is integration of the Gaussian moment at a random variance.
Normalization corresponds exactly to probability mass one.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open Polynomial MeasureTheory Variance
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1500000

/-- Includes the zeroth power, hence finiteness of the measure. -/
def HasMoments (μ : Measure ℝ≥0) : Prop :=
  ∀ n : ℕ, Integrable (fun x : ℝ≥0 => (x:ℝ)^n) μ

variable {μ ν : Measure ℝ≥0}

theorem HasMoments.finite (h : HasMoments μ) : IsFiniteMeasure μ := by
  have ht := h 0
  simp only [pow_zero,integrable_const_iff,one_ne_zero,false_or] at ht
  exact ht

theorem HasMoments.polynomial (h : HasMoments μ) (p : ℂ[X]) :
    Integrable (fun x : ℝ≥0 => p.eval ((x:ℝ):ℂ)) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial,← Complex.ofReal_pow]
    exact (Integrable.ofReal (𝕜 := ℂ) (h n)).const_mul a

def average (h : HasMoments μ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ x : ℝ≥0, p.eval ((x:ℝ):ℂ) ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (h.polynomial p) (h.polynomial q)
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul _ _

theorem average_power (h : HasMoments μ) (n : ℕ) :
    average h (X^n) = Complex.ofReal (∫ x : ℝ≥0, (x:ℝ)^n ∂μ) := by
  change (∫ x : ℝ≥0, ((X:ℂ[X])^n).eval ((x:ℝ):ℂ) ∂μ) = _
  simp only [eval_pow,eval_X,← Complex.ofReal_pow,integral_complex_ofReal]

def mixture (h : HasMoments μ) : P →ₗ[ℂ] ℂ := (average h).comp poly

theorem mixture_apply (h : HasMoments μ) (p : P) :
    mixture h p = ∫ x : ℝ≥0, moment (Real.sqrt (x:ℝ)) p ∂μ := by
  change (∫ x : ℝ≥0, (poly p).eval ((x:ℝ):ℂ) ∂μ) = _
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => poly_sqrt p x.property)

theorem mixture_one (h : HasMoments μ) :
    mixture h 1 = ((μ.real Set.univ : ℝ) : ℂ) := by
  rw [mixture_apply]
  simp only [moment_one,integral_const,Complex.real_smul,mul_one]

theorem mixture_normalized (h : HasMoments μ) : mixture h 1 = 1 ↔ IsProbabilityMeasure μ := by
  rw [mixture_one,Complex.ofReal_eq_one,measureReal_def,ENNReal.toReal_eq_one_iff,isProbabilityMeasure_iff]

theorem mixture_invariant (h : HasMoments μ) : Invariant (mixture h) := pullback _

theorem mixture_positive (h : HasMoments μ) : Positive (mixture h) := by
  intro p
  rw [mixture_apply]
  simp only [moment_sq,integral_complex_ofReal]
  exact ⟨rfl,integral_nonneg (fun _ => sq_nonneg _)⟩

theorem mixture_ordered (h : HasMoments μ) (p : P) (hp : ∀ f, 0 ≤ (p.val f).re) :
    0 ≤ (mixture h p).re := by
  change 0 ≤ RCLike.re (∫ x : ℝ≥0, (poly p).eval ((x:ℝ):ℂ) ∂μ)
  rw [← integral_re (h.polynomial _)]
  apply integral_nonneg
  intro x
  change 0 ≤ ((poly p).eval ((x:ℝ):ℂ)).re
  rw [poly_sqrt p (t := (x:ℝ)) x.property]
  exact moment_nonneg _ _ hp

private def realPart (r : ℂ[X] →ₗ[ℂ] ℂ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (r (liftR p)).re
  map_add' _ _ := by rw [map_add,map_add,Complex.add_re]
  map_smul' m p := by
    rw [smul_eq_C_mul,map_mul liftR,liftR_C,C_mul',map_smul]
    simp

theorem Stieltjes.represent {r : ℂ[X] →ₗ[ℂ] ℂ} (hr : Stieltjes r) :
    ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), average h = r := by
  obtain ⟨μ,hm⟩ := Ray.power_moments (realPart r) (fun p hp => (hr.real_nonneg p hp).2)
  refine ⟨μ,fun n => (hm n).1,monomial_ext (fun n => ?_)⟩
  have hn : OnRay (X^n) := by
    intro t ht
    rw [eval_pow,eval_X]
    exact pow_nonneg ht _
  have hi := (hr.real_nonneg (X^n) hn).1
  rw [average_power,(hm n).2]
  change ((r (liftR (X^n))).re:ℂ) = _
  rw [map_pow liftR,liftR_X] at hi ⊢
  exact Complex.ext rfl hi.symm

theorem representation (ℓ : P →ₗ[ℂ] ℂ) :
    Invariant ℓ ∧ Positive ℓ ↔ ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), mixture h = ℓ := by
  constructor
  · intro he
    obtain ⟨r,⟨hr,rfl⟩,_⟩ := (classification ℓ).mp he
    obtain ⟨μ,h,rfl⟩ := hr.represent
    exact ⟨μ,h,rfl⟩
  rintro ⟨μ,h,rfl⟩
  exact ⟨mixture_invariant h,mixture_positive h⟩

theorem states (ℓ : P →ₗ[ℂ] ℂ) :
    Invariant ℓ ∧ Positive ℓ ∧ ℓ 1 = 1 ↔
      ∃ (μ : Measure ℝ≥0) (h : HasMoments μ), IsProbabilityMeasure μ ∧ mixture h = ℓ := by
  constructor
  · rintro ⟨hi,hp,h1⟩
    obtain ⟨μ,h,rfl⟩ := (representation ℓ).mp ⟨hi,hp⟩
    exact ⟨μ,h,(mixture_normalized h).mp h1,rfl⟩
  rintro ⟨μ,h,hu,rfl⟩
  exact ⟨mixture_invariant h,mixture_positive h,(mixture_normalized h).mpr hu⟩

theorem Invariant.ordered {ℓ : P →ₗ[ℂ] ℂ} (hi : Invariant ℓ) (h : Positive ℓ)
    (p : P) (hp : ∀ f, 0 ≤ (p.val f).re) : 0 ≤ (ℓ p).re := by
  obtain ⟨μ,hμ,rfl⟩ := (representation ℓ).mp ⟨hi,h⟩
  exact mixture_ordered hμ _ hp

/-- Polynomial tests distinguish moments, with no assertion of measure uniqueness. -/
theorem mixture_eq_iff (h : HasMoments μ) (k : HasMoments ν) :
    mixture h = mixture k ↔ ∀ n : ℕ,
      (∫ x : ℝ≥0, (x:ℝ)^n ∂μ) = ∫ x : ℝ≥0, (x:ℝ)^n ∂ν := by
  constructor
  · intro he n
    have hu := DFunLike.congr_fun he (unitLift (X^n))
    rwa [mixture,mixture,LinearMap.comp_apply,LinearMap.comp_apply,poly_unitLift,
      average_power,average_power,Complex.ofReal_inj] at hu
  intro he
  have h' : average h = average k := monomial_ext (fun n => by
    rw [average_power,average_power,he n])
  rw [mixture,mixture,h']

#print axioms Stieltjes.represent
#print axioms representation
#print axioms states
#print axioms Invariant.ordered
#print axioms mixture_eq_iff
end ADM.Quantum.HalfFock.Moments
