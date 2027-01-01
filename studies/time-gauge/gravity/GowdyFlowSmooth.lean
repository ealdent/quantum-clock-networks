import GowdyFlowSmoothWave
import GowdyCauchyGeometry

/-! # Joint smoothness of the reconstructed Gowdy vacuum on every positive-time slice -/
noncomputable section
namespace ADM.Gowdy
open Set Filter
open scoped ContDiff Topology ENat
set_option maxHeartbeats 810000

variable {φ γ : Field}

/-- The actual Fréchet derivative of the metric potential is the smooth wave current. -/
theorem Potential.smooth_infty (h : Potential φ γ) (hφ : Smooth2 φ)
    (ht : ContDiffOn ℝ ∞ (dt φ) halfPlane) (hx : ContDiffOn ℝ ∞ (dx φ) halfPlane) :
    ContDiffOn ℝ ∞ γ halfPlane := by
  have he : ContDiffOn ℝ ∞ (energy φ) halfPlane :=
    (contDiffOn_fst.div_const 2).mul ((ht.pow 2).add (hx.pow 2))
  have hf : ContDiffOn ℝ ∞ (flux φ) halfPlane := (contDiffOn_fst.mul ht).mul hx
  have hc : ContDiffOn ℝ ∞ (current φ) halfPlane :=
    (he.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (hf.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
  rw [contDiffOn_infty_iff_fderiv_of_isOpen halfPlane_open]
  exact ⟨fun q hq => (h.hasFDeriv hφ q hq).differentiableAt.differentiableWithinAt,
    hc.congr (fun q hq => (h.hasFDeriv hφ q hq).fderiv)⟩

namespace Cauchy
variable {d : Data} {s c : ℝ}

/-- No restriction on the constant offset or the residual momentum is needed
for smoothness on the cover. The latter controls periodicity of the potential. -/
theorem Data.gamma_smooth (hd : d.Circle) (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p)
    (hs : 0 < s) (c : ℝ) : ContDiffOn ℝ ∞ (d.gamma s c) halfPlane :=
  (reconstruct_potential (d.solution_c2 hs) (d.solution_wave hs) hs c).smooth_infty
    (d.solution_c2 hs) (Data.solution_dt_smooth hd hg hp hs) (Data.solution_dx_smooth hd hg hp hs)

/-- Every development of smooth periodic data in this chart is jointly smooth. -/
theorem Development.smooth (h : Development d s c φ γ) (hs : 0 < s)
    (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p) :
    ContDiffOn ℝ ∞ φ halfPlane ∧ ContDiffOn ℝ ∞ γ halfPlane := by
  obtain ⟨hd, hz⟩ := h.necessary hs
  obtain ⟨h₁, h₂⟩ := h.unique (Data.develop hd hz hs c) hs
  exact ⟨(Data.solution_smooth hd hg hp hs).congr h₁, (Data.gamma_smooth hd hg hp hs c).congr h₂⟩

theorem Data.develop_smooth (hd : d.Circle) (hz : d.momentum = 0)
    (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p) (hs : 0 < s) (c : ℝ) :
    Development d s c (d.solution s) (d.gamma s c) ∧
    ContDiffOn ℝ ∞ (d.solution s) halfPlane ∧ ContDiffOn ℝ ∞ (d.gamma s c) halfPlane :=
  ⟨Data.develop hd hz hs c, Data.solution_smooth hd hg hp hs, Data.gamma_smooth hd hg hp hs c⟩

end Cauchy

#print axioms Potential.smooth_infty
#print axioms Cauchy.Data.gamma_smooth
#print axioms Cauchy.Development.smooth
#print axioms Cauchy.Data.develop_smooth

end ADM.Gowdy
