import EinsteinLoopCritical

/-! # Terminal phase contributions and incomplete subtractions -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable (e : Catalog) {s t c : ℝ} (u : ℝ) {f : ℝ → ℂ}

def residualPhase (s t c u : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) : ℝ :=
  (dyson e s t c u f K).im + ∑ g ∈ cutoff e K, (subtraction s t c f g.val n).im

theorem residualPhase_succ (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) :
    residualPhase e s t c u f n K = residualPhase e s t c u f (n+1) K +
    ∑ g ∈ cutoff e K, phaseAt s t c f n g.val := by
  simp only [residualPhase,phaseAt,cost,Complex.sub_im,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  ring

theorem seven (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0) :
    Tendsto (residualPhase e s t c u f 7) atTop (𝓝 (-(∑' g, corrected e s t c f g)).im) := by
  have he := (Complex.continuous_im.tendsto _).comp (dyson_corrected e u h hr hc)
  simpa only [Function.comp_def,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,
    phaseShift,residualPhase] using he

theorem six_insufficient (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Tendsto (residualPhase e s t c u f 6) atTop atTop := by
  have he := (critical_six h hc ha).escape e
  have hz := seven e u h hr hc
  refine tendsto_atTop.mpr fun R => ?_
  let x := (-(∑' g, corrected e s t c f g)).im
  filter_upwards [he.eventually (eventually_ge_atTop (R+1-x)),
    hz.eventually (lt_mem_nhds (show x-1<x by linarith))] with K hK hK'
  rw [residualPhase_succ]
  linarith

theorem five_insufficient (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Tendsto (residualPhase e s t c u f 5) atTop atTop := by
  have he := (critical_five h hr hc ha).escape e
  have hz := six_insufficient e u h hr hc ha
  refine tendsto_atTop.mpr fun R => ?_
  filter_upwards [he.eventually (eventually_ge_atTop 0),
    hz.eventually (eventually_ge_atTop R)] with K hK hK'
  rw [residualPhase_succ]
  exact le_add_of_le_of_nonneg hK' hK

#print axioms seven
#print axioms six_insufficient
#print axioms five_insufficient
end ADM.Quantum.HJ.TensorCubic.Loop
