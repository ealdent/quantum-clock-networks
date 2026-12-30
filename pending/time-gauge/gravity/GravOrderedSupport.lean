import GravOrderedStates

/-! Exact polynomial relations among the two readings are forced by a
single zero quadratic test, independently of moment determinacy. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial MeasureTheory Weight
open Stationary (Critical)
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

variable (u : Interaction) (r : Critical u) {μ ν : Measure K}

open Filter

def realTest (p : RealPoly) : Test u := canonical u (complexify p)

theorem gaussian_realTest (x : K) (p : RealPoly) :
    gaussian u r x.2 (Real.sqrt x.1) (realTest u p) = ↑(atR x p) := by
  rw [← at_gaussian,realTest,universal_canonical,value_complexify]

theorem mixture_realTest (h : MixedMoments μ) (p : RealPoly) :
    mixture u r h (realTest u p) = ↑(∫ x, atR x p ∂μ) := by
  rw [mixture_apply]
  simp only [gaussian_realTest,integral_complex_ofReal]

theorem MixedMoments.real (h : MixedMoments μ) (p : RealPoly) :
    Integrable (fun x => atR x p) μ := by
  have hi : Integrable (fun x => (value (complexify p) x).re) μ :=
    (h.polynomial (complexify p)).re
  simpa only [value_complexify,Complex.ofReal_re] using hi

theorem support (h : MixedMoments μ) (p : RealPoly) (hp : OnK p) :
    (mixture u r h (realTest u p)).re = 0 ↔ ∀ᵐ x ∂μ, atR x p = 0 := by
  rw [mixture_realTest,Complex.ofReal_re,integral_eq_zero_iff_of_nonneg hp (h.real p)]
  rfl

theorem quadratic_relation (h : MixedMoments μ) (p : RealPoly) :
    mixture u r h (realTest u (p^2)) = 0 ↔ ∀ᵐ x ∂μ, atR x p = 0 := by
  rw [mixture_realTest,Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x => show 0 ≤ atR x (p^2) by
      rw [map_pow]; exact sq_nonneg _) (h.real _)]
  change (∀ᵐ x ∂μ, atR x (p^2) = 0) ↔ _
  simp only [map_pow,sq_eq_zero_iff]

theorem sharp_iff (h : MixedMoments μ) (w : ℝ) :
    Sharp u w (mixture u r h) ↔ ∀ᵐ x ∂μ, x.2 = w := by
  constructor
  · intro hs
    let p : RealPoly := X - C (C w)
    have hp (x : K) : atR x p = x.2 - w := by simp [atR_def,p]
    have hz : mixture u r h (realTest u (p^2)) = 0 := by
      rw [← sub_self ((w:ℂ) • mixture u r h (realTest u p))]
      nth_rw 1 [← hs]
      have hf : Integrable (fun x : K =>
          (w:ℂ) • gaussian u r x.2 (Real.sqrt x.1) (realTest u p)) μ :=
        (gaussian_integrable u r h (realTest u p)).smul (w:ℂ)
      rw [mixture_apply,mixture_apply,mixture_apply,← integral_smul,
        ← integral_sub (gaussian_integrable u r h _) hf]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [(gaussian_state u r x.2 (Real.sqrt x.1)).2.1,gaussian_realTest,
          gaussian_realTest,map_pow,hp,Complex.ofReal_pow,Complex.ofReal_sub,smul_eq_mul,smul_eq_mul]
      ring
    simpa only [hp,sub_eq_zero] using (quadratic_relation u r h p).mp hz
  · intro he p
    rw [mixture_apply,mixture_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    exact ((gaussian_state u r x.2 (Real.sqrt x.1)).2.1 p).trans (by rw [hx])

#print axioms quadratic_relation
#print axioms sharp_iff
end ADM.Quantum.GravStationary.Ordered
