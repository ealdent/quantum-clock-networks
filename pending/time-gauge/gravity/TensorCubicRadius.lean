import TensorCubicGroup
import WickRadiusAnalytic

/-! # Every active smooth gravitational pulse has zero vacuum Taylor radius -/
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

open Wick
open scoped ComplexConjugate

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

variable (ha : ∃ x ∈ Ioo s t, f x ≠ 0)
include h ha

theorem active :
    ∃ g : Ordered e, matrix e s t c f g allUp ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := ha
  by_contra! hz
  have h0 : Bump s t (0 : ℝ → ℂ) := ⟨contDiff_const,Filter.EventuallyEq.rfl,
    Filter.EventuallyEq.rfl⟩
  apply hn
  apply Scan.from_all h.toBump h0 h.ne (hx.1.trans hx.2) e 0 _ (Ioo_subset_Icc_self hx)
  intro g
  rw [← integrated_source h.toBump h.ne g e,← integrated_source h0 h.ne g e]
  simp only [Pi.zero_apply,zero_mul,intervalIntegral.integral_zero]
  have a : transition s t c f (Burst.orient e g).val = 0 := by
    rw [← h.pure h.ne]
    exact mul_eq_zero_of_right _ (hz _)
  rw [← integrated_source h.toBump h.ne _ e] at a
  simpa only [orient_rate] using a

theorem taylor_diverges (α : ℝ) (hα : α ≠ 0) :
    Tendsto (fun n : ℕ => ‖((α:ℂ)^n / (n.factorial:ℂ)) •
      iteratedDeriv n (h.preparation e u) 0‖) atTop atTop := by
  obtain ⟨g,hg⟩ := h.active e ha
  have hp := vacuum_taylor_tendsto e c u _ (h.matrix_rapid h.ne e) g hg
    ((α:ℂ)*Complex.I) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) Complex.I_ne_zero)
  apply hp.congr'
  filter_upwards with n
  rw [h.at_origin,smul_smul,mul_pow,div_mul_eq_mul_div]
  rfl

theorem overlap_not_analytic :
    ¬AnalyticAt ℝ (fun a => ⟪Torus.state e c u,h.preparation e u a⟫_ℂ) 0 := by
  intro ho
  obtain ⟨g,hg⟩ := h.active e ha
  apply vacuum_overlap_not_analytic e c u _ (h.matrix_rapid h.ne e)
    (h.symmetry e) _ (h.extend e u).generates g hg
  have hi : AnalyticAt ℝ (fun a : ℝ => -a) 0 := analyticAt_id.neg
  have hn : AnalyticAt ℝ (fun a => ⟪Torus.state e c u,h.preparation e u a⟫_ℂ)
      ((fun a : ℝ => -a) 0) := by simpa using ho
  simpa only [Function.comp_def,preparation,flow,neg_neg] using hn.comp hi

theorem not_analytic : ¬AnalyticAt ℝ (h.preparation e u) 0 := by
  intro hA
  apply h.overlap_not_analytic e u ha
  exact (((innerSL ℂ (Torus.state e c u)).restrictScalars ℝ).analyticAt _).comp hA

#print axioms active
#print axioms taylor_diverges
#print axioms overlap_not_analytic
#print axioms not_analytic

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
