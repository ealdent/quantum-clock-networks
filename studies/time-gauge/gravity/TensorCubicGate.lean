import TensorCubicEscape
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth, bounded real cutoffs with an unbounded abrupt-switch limit -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

def gate (s t : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  ((Real.smoothTransition ((n:ℝ)*(r-s)-1) * Real.smoothTransition ((n:ℝ)*(t-r)-1) : ℝ):ℂ)

theorem gate_bump (s t : ℝ) (n : ℕ) : Bump s t (gate s t n) := by
  constructor
  · have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have a : ContDiff ℝ ∞ (fun r => (n:ℝ)*(r-s)-1) := by fun_prop
    have b : ContDiff ℝ ∞ (fun r => (n:ℝ)*(t-r)-1) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp ((h.comp a).mul (h.comp b))
  · have a : Continuous (fun r => (n:ℝ)*(r-s)-1) := by fun_prop
    filter_upwards [a.continuousAt (x:=s) (gt_mem_nhds (by norm_num : (n:ℝ)*(s-s)-1 < (0:ℝ)))] with r hr
    simp only [gate,Real.smoothTransition.zero_of_nonpos (show (n:ℝ)*(r-s)-1 ≤ 0 from
      le_of_lt hr),zero_mul,Complex.ofReal_zero,Pi.zero_apply]
  · have a : Continuous (fun r => (n:ℝ)*(t-r)-1) := by fun_prop
    filter_upwards [a.continuousAt (x:=t) (gt_mem_nhds (by norm_num : (n:ℝ)*(t-t)-1 < (0:ℝ)))] with r hr
    simp only [gate,Real.smoothTransition.zero_of_nonpos (show (n:ℝ)*(t-r)-1 ≤ 0 from
      le_of_lt hr),mul_zero,Complex.ofReal_zero,Pi.zero_apply]

theorem gate_le (s t : ℝ) (n : ℕ) (r : ℝ) : ‖gate s t n r‖ ≤ 1 := by
  rw [gate,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem gate_interior (r : ℝ) (hr : r ∈ Ioo s t) :
    ∀ᶠ n in atTop, gate s t n r = 1 := by
  have v (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*a-1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/a))] with n hn
    linarith [(div_le_iff₀ ha).mp hn]
  filter_upwards [v _ (sub_pos.mpr hr.1),v _ (sub_pos.mpr hr.2)] with n h k
  rw [gate,Real.smoothTransition.one_of_one_le h,Real.smoothTransition.one_of_one_le k]
  norm_num

theorem gate_diverges (e : Catalog) (u : ℝ) (hc : c ≠ 0) (hst : s < t) :
    Tendsto (fun n => ‖pulse e s t c u (gate s t n)‖) atTop atTop :=
  unbounded e u hc hst (gate_bump _ _) (gate_le _ _) (fun r hr =>
    tendsto_const_nhds.congr' ((gate_interior r hr).mono (fun _ h => h.symm)))

#print axioms gate_bump
#print axioms gate_diverges

end Window

end ADM.Quantum.HJ.TensorCubic
