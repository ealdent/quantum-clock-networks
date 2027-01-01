import TensorCubicEdgeLocal

/-! # Equality of the second jets gives identical cutoff corrections -/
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

theorem local_same (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : jet f r = jet p r) (g : Triad) :
    localTerm c f 3 g r = localTerm c p 3 g r := by
  apply congrArg (gain c g * ·)
  apply Finset.sum_congr rfl
  intro j hj
  simp only [boundary,weighted,height_same hf hp hc h (Finset.mem_range.mp hj)]

theorem local_sub (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (r : ℝ) (g : Triad) :
    localTerm c (f-p) 3 g r = localTerm c f 3 g r - localTerm c p 3 g r := by
  rw [localTerm,localTerm,localTerm,← mul_sub]
  apply congrArg (gain c g * ·)
  rw [tracePart,tracePart,tracePart,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [boundary,weighted,height_sub hf hp hc]
  ring

variable (e : Catalog) (u : ℝ)

def offset (e : Catalog) (c u : ℝ) (f : ℝ → ℂ) (r : ℝ) :=
  dressing e c u f 3 r

theorem same (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : jet f r = jet p r) :
    offset e c u f r = offset e c u p r := by
  funext K
  simp only [offset,dressing,local_same hf hp hc h]

theorem diff (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0) (r : ℝ) :
    offset e c u (f-p) r = offset e c u f r - offset e c u p r := by
  funext K
  simp only [offset,dressing,Pi.sub_apply,← Finset.sum_sub_distrib,Burst.term,
    local_sub hf hp hc,sub_smul]

theorem vanishes (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (hr : jet f r = 0) :
    offset e c u f r = 0 := by
  have hs := silent_three.mpr (jet_zero.mp hr)
  funext K
  simp [offset,dressing,localTerm,trace_zero hs hf hc,Burst.term]

#print axioms same
#print axioms diff
#print axioms vanishes

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
