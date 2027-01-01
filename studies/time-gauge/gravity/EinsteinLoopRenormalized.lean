import EinsteinLoopPhase
import EinsteinConeThreshold

/-! # Absolute convergence with a local phase subtraction -/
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


variable (e : Catalog) {s t c : ℝ} {f : ℝ → ℂ}

theorem term_estimate (h : Bump s t f) (hc : c ≠ 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Triad,
      ‖term e s t c f g - subtraction s t c f g n‖ ≤
        density c g * (C / (frequencies g).sum^(n+1)) := by
  have hv := slow_control h hc
  obtain ⟨C,hC,hb⟩ := estimate hv hv c n
  refine ⟨C,hC,fun g => ?_⟩
  have k := (frequencies g).positive
  rw [term_eq e hc,subtraction,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (density_nonneg c g)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos k _)).mpr (hb g _ k))
    (density_nonneg _ _)

def corrected (s t c : ℝ) (f : ℝ → ℂ) (g : Ordered e) :=
  term e s t c f g.val - subtraction s t c f g.val 7

def phaseShift (s t c : ℝ) (f : ℝ → ℂ) (K : Finset Site) : ℝ :=
  ∑ g ∈ cutoff e K, (subtraction s t c f g.val 7).im

theorem radial_bound (h : Bump s t f) (hc : c ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : Ordered e,
      ‖corrected e s t c f g‖ ≤
        L * (1 / ((frequencies g.val).sum^4 * (frequencies g.val).prod)) := by
  obtain ⟨D,hD,hv⟩ := V_bound
  obtain ⟨C,hC,hb⟩ := term_estimate e h hc 7
  refine ⟨4*hubble c^6*D^2*C,by positivity,fun g => ?_⟩
  have k := (frequencies g.val).positive
  have p := prod_pos (frequencies g.val)
  apply (hb g.val).trans
  rw [density_eq]
  calc
    _ ≤ 4 * hubble c^6 * (D * (frequencies g.val).sum^2)^2 / (frequencies g.val).prod *
        (C / (frequencies g.val).sum^(7+1:ℕ)) := by gcongr; exact hv _
    _ = _ := by field_simp; ring

theorem absolute (h : Bump s t f) (hc : c ≠ 0) :
    Summable (fun g => ‖corrected e s t c f g‖) := by
  obtain ⟨L,_,hb⟩ := radial_bound e h hc
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ((Shell.upper e).mul_left L)

theorem sum_eq (h : Bump s t f) (hc : c ≠ 0) (K : Finset Site) :
    total e s t c f K - (phaseShift e s t c f K : ℂ) * Complex.I =
      ∑ g ∈ cutoff e K, corrected e s t c f g := by
  rw [total,phaseShift,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he := Complex.re_add_im (subtraction s t c f g.val 7)
  rw [subtraction_re h hc,Complex.ofReal_zero,zero_add] at he
  rw [corrected,he]

theorem renormalized (h : Bump s t f) (hc : c ≠ 0) :
    Tendsto (fun K => total e s t c f K - (phaseShift e s t c f K : ℂ) * Complex.I)
      atTop (𝓝 (∑' g, corrected e s t c f g)) := by
  simp only [sum_eq e h hc]
  exact (absolute e h hc).of_norm.hasSum.comp (cutoff_tendsto e)

theorem renormalized_re (h : Bump s t f) (hc : c ≠ 0) (u : ℝ) :
    (∑' g, corrected e s t c f g).re = ‖Window.pulse e s t c u f‖^2/2 := by
  have hs := (Complex.continuous_re.tendsto _).comp (renormalized e h hc)
  simp only [Function.comp_def,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
    sub_zero] at hs
  exact tendsto_nhds_unique hs (real_limit e h hc u)

#print axioms term_estimate
#print axioms radial_bound
#print axioms absolute
#print axioms renormalized
#print axioms renormalized_re
end ADM.Quantum.HJ.TensorCubic.Loop
