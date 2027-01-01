import EinsteinLoopCriterion
import EinsteinLoopLogarithm

/-! # Sharp second-order vacuum phase for the switched TT Einstein vertex

Theorems `dyson_real`, `dyson_escape`, `dyson_corrected`, and `sharp` concern
finite products of the Wick vertex followed by the finite-site cutoff limit.
The final two local phase terms and the corresponding incomplete sums
diverge logarithmically, using radial frequency cutoffs.
-/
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


theorem Logarithmic.add {a b : ℕ → ℝ} (ha : Logarithmic a) (hb : Logarithmic b) :
    Logarithmic (fun N => a N + b N) := by
  obtain ⟨L,U,hl,hu,he⟩ := ha
  obtain ⟨M,V,hm,hv,hf⟩ := hb
  refine ⟨L+M,U+V,by positivity,by positivity,?_⟩
  filter_upwards [he,hf] with N hn hk
  rw [add_mul,add_mul]
  exact ⟨add_le_add hn.1 hk.1,add_le_add hn.2 hk.2⟩

theorem Logarithmic.add_limit {a b : ℕ → ℝ} {x : ℝ}
    (ha : Logarithmic a) (hb : Tendsto b atTop (𝓝 x)) :
    Logarithmic (fun N => b N + a N) := by
  obtain ⟨L,U,hl,hu,he⟩ := ha
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨L/2,2*U,by positivity,by positivity,?_⟩
  filter_upwards [he,hb.eventually (lt_mem_nhds (show x-1<x by linarith)),
    hb.eventually (gt_mem_nhds (show x<x+1 by linarith)),
    ht.eventually (eventually_ge_atTop ((1-x)/(L/2))),
    ht.eventually (eventually_ge_atTop ((x+1)/U))] with N hn h₁ h₂ h₃ h₄
  have h₅ := (div_le_iff₀ (half_pos hl)).mp h₃
  have h₆ := (div_le_iff₀ hu).mp h₄
  exact ⟨by linarith [hn.1],by linarith [hn.2]⟩

variable (e : Catalog) {s t c : ℝ} (u : ℝ) {f : ℝ → ℂ}

theorem terminal_costs (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Logarithmic (radial e (phaseAt s t c f 5)) ∧
    Logarithmic (radial e (phaseAt s t c f 6)) :=
  ⟨(critical_five h hr hc ha).logarithmic e,(critical_six h hc ha).logarithmic e⟩

theorem terminal_residuals (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Logarithmic (fun N => (atOrder e s t c u f 5 (sites N)).im) ∧
    Logarithmic (fun N => (atOrder e s t c u f 6 (sites N)).im) := by
  obtain ⟨h₅,h₆⟩ := terminal_costs e h hr hc ha
  have hz := (seven e u h hr hc).comp sites_tendsto
  have hh : Logarithmic (fun N => residualPhase e s t c u f 6 (sites N)) := by
    simp_rw [residualPhase_succ e u s t c f 6]
    exact h₆.add_limit hz
  simp_rw [atOrder_im,residualPhase_succ e u s t c f 5]
  exact ⟨hh.add h₅,hh⟩

#print axioms dyson_real
#print axioms dyson_escape
#print axioms dyson_corrected
#print axioms sharp
#print axioms terminal_costs
#print axioms terminal_residuals
end ADM.Quantum.HJ.TensorCubic.Loop
