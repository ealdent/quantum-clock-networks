import GravOrderedSupport

/-! Each fixed Gaussian pair is singled out among ordered normalized
amplitudes by a single test. The sign here holds on the prepared cone. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial MeasureTheory Weight
open Stationary (Critical)
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

variable (u : Interaction) (r : Critical u) {μ ν : Measure K}


def gap (a : K) : RealPoly := (C X - C (C (a.1:ℝ)))^2 + (X - C (C a.2))^2

theorem gap_value (a x : K) :
    atR x (gap a) = ((x.1:ℝ) - a.1)^2 + (x.2 - a.2)^2 := by
  simp [gap,atR_def]

theorem gap_positive (a : K) : OnK (gap a) := fun x => by rw [gap_value]; positivity

theorem gap_zero (a x : K) : atR x (gap a) = 0 ↔ x = a := by
  rw [gap_value]
  constructor
  · intro h
    have h1 : ((x.1:ℝ) - a.1)^2 = 0 := by linarith [sq_nonneg ((x.1:ℝ) - a.1),sq_nonneg (x.2-a.2)]
    have h2 : (x.2-a.2)^2 = 0 := by linarith
    exact Prod.ext (NNReal.eq (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
  rintro rfl
  simp

theorem gap_nonneg (h : MixedMoments μ) (a : K) :
    0 ≤ (mixture u r h (realTest u (gap a))).re := by
  rw [mixture_realTest,Complex.ofReal_re]
  exact integral_nonneg (gap_positive a)

theorem gaussian_gap (a : K) :
    gaussian u r a.2 (Real.sqrt a.1) (realTest u (gap a)) = 0 := by
  rw [gaussian_realTest,(gap_zero a a).mpr rfl,Complex.ofReal_zero]

theorem gap_support (h : MixedMoments μ) (a : K) :
    (mixture u r h (realTest u (gap a))).re = 0 ↔ ∀ᵐ x ∂μ, x = a := by
  rw [support u r h _ (gap_positive a)]
  simp only [gap_zero]

theorem mixture_single (h : MixedMoments μ) (a : K) (ha : ∀ᵐ x ∂μ, x = a) :
    mixture u r h = mixture u r h (start _) • gaussian u r a.2 (Real.sqrt a.1) := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply,smul_eq_mul,mixture_apply,mixture_apply,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  subst x
  rw [(gaussian_state u r a.2 (Real.sqrt a.1)).2.2.2,one_mul]

theorem exposed {J : Test u →ₗ[ℂ] ℂ} (hj : Joint u r J) (hp : OrderPositive J)
    (hn : J (start _) = 1) (a : K) :
    0 ≤ (J (realTest u (gap a))).re ∧
    ((J (realTest u (gap a))).re = 0 ↔ J = gaussian u r a.2 (Real.sqrt a.1)) := by
  obtain ⟨μ,h,rfl⟩ := (representation u r J).mp ⟨hj,hp⟩
  refine ⟨gap_nonneg u r h a,fun hz => ?_,fun he => ?_⟩
  · have e := mixture_single u r h a ((gap_support u r h a).mp hz)
    rwa [hn,one_smul] at e
  · rw [he,gaussian_gap,Complex.zero_re]

#print axioms exposed
end ADM.Quantum.GravStationary.Ordered
