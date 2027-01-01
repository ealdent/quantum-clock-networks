import TensorCubicEdgeDressing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Two endpoint corrections can be compared through a single smooth profile -/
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

namespace Edge
open Scan
variable {r : ℝ}

variable {p : ℝ → ℂ}

theorem splice (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (h : s ≠ t) :
    ∃ v : ℝ → ℂ, ContDiff ℝ ∞ v ∧ jet v s = jet f s ∧ jet v t = jet p t := by
  let y (r : ℝ) := 3*((r-s)/(t-s))-1
  have hy : ContDiff ℝ ∞ y := by unfold y; fun_prop
  have hs : y s < 0 := by simp [y]
  have ht : 1 < y t := by simp [y,div_self (sub_ne_zero.mpr h.symm)]; norm_num
  let w (r : ℝ) := (Real.smoothTransition (y r) : ℂ)
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp
    ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).comp hy)
  refine ⟨fun r => f r + w r * (p r - f r),hf.add (hw.mul (hp.sub hf)),jet_germ ?_,jet_germ ?_⟩
  · filter_upwards [(hy.continuous.continuousAt (x:=s)) (gt_mem_nhds hs)] with r hr
    simp only [w,Real.smoothTransition.zero_of_nonpos (le_of_lt (show y r < 0 from hr)),
      Complex.ofReal_zero,zero_mul,add_zero]
  · filter_upwards [(hy.continuous.continuousAt (x:=t)) (lt_mem_nhds ht)] with r hr
    simp only [w,Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < y r from hr)),
      Complex.ofReal_one,one_mul]
    abel

variable (e : Catalog) (u : ℝ)

theorem mismatch (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : s ≠ t) (hj : ¬ (jet f s = 0 ∧ jet p t = 0)) :
    Tendsto (fun K => ‖offset e c u p t K - offset e c u f s K‖) atTop atTop := by
  obtain ⟨v,hv,hs,ht⟩ := splice hf hp h
  rw [← same e u hv hp hc ht,← same e u hv hf hc hs]
  have he : ¬ (clean v s ∧ clean v t) := by rwa [← jet_zero,← jet_zero,hs,ht]
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [(physical_escape e u hv hc h he).eventually
      (eventually_ge_atTop (M + (‖result e s t c u v‖+1))),
    (limit e u hv hc s t).norm.eventually_lt_const
      (show ‖result e s t c u v‖ < ‖result e s t c u v‖+1 by linarith)] with K hb hb'
  have hw := norm_sub_norm_le (finite e s t c u v K) (cut e s t c u v 3 K)
  rw [cut,sub_sub_cancel] at hw
  apply le_trans _ hw
  unfold cut at hb'
  linarith

#print axioms splice
#print axioms mismatch

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
