import SliceSlopeFrame
import SliceMixed
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Uniform admissibility of almost horizontal jets and small slope perturbations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 900000

namespace ConeGraph

variable {f : Frame} {t s : ℝ} {x y : X} {k : Fin 3} {F : X → ℝ}

private def patch (t : ℝ) (a : ℝ × Cov) (z : X) : Jet :=
  ((t + a.1, z), a.2.prod (ContinuousLinearMap.id ℝ X))

private theorem patch_continuous (t : ℝ) : Continuous (Function.uncurry (patch t)) := by
  exact ((continuous_const.add continuous_fst.fst).prodMk continuous_snd).prodMk
    ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := X) (F := ℝ) (G := X) ℝ).continuous.comp
      (continuous_fst.snd.prodMk continuous_const))

private theorem graph_jet (z : X) (hd : DifferentiableAt ℝ F z) (t : ℝ) :
    jet (slopeGraph F) z = patch t (F z - t, fderiv ℝ F z) z := by
  apply Prod.ext
  · exact Prod.ext (by simp [slopeGraph, jet, patch]) rfl
  · exact (hd.hasFDerivAt.prodMk (hasFDerivAt_id z)).fderiv

/-- A single height and slope radius works over a compact cell. -/
theorem tube {K : Set X} (hK : IsCompact K)
    (ht : ∀ z ∈ K, jet (fun w : X => (t, w)) z ∈ f.dom) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : X → ℝ, Differentiable ℝ F →
      (∀ z ∈ K, |F z - t| < δ ∧ ‖fderiv ℝ F z‖ < δ) →
        ∀ z ∈ K, jet (slopeGraph F) z ∈ f.dom := by
  have hpatch : ∀ᶠ a in 𝓝 (0 : ℝ × Cov), ∀ z ∈ K, patch t a z ∈ f.dom := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    apply (patch_continuous t).continuousAt.eventually
    apply f.isOpen.mem_nhds
    have hh : jet (slopeGraph (fun _ => t)) z = patch t 0 z := by
      rw [graph_jet z (differentiableAt_const t) t]
      simp
      rfl
    change patch t 0 z ∈ f.dom
    rw [← hh]
    exact ht z hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp hpatch
  refine ⟨δ,hδ,fun F hd h z hz => ?_⟩
  rw [graph_jet z (hd z) t]
  refine hsub (show dist (F z - t, fderiv ℝ F z) 0 < δ from ?_) z hz
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_lt (h z hz).1 (h z hz).2

/-- Add independent infinitesimal slopes on an already admissible zero-slope graph.
The needed slope neighborhood can depend on the pair of events. -/
theorem perturb {K : Set X} (hK : IsCompact K)
    (hk : Real.cos (x k - y k) ≠ 1) (hF : SlopeRealizes F x y t s 0 0)
    (hdom : ∀ z ∈ K, jet (slopeGraph F) z ∈ f.dom) :
    ∀ᶠ pq in 𝓝 ((0,0) : X × X), ∃ G, SlopeRealizes G x y t s pq.1 pq.2 ∧
      ∀ z ∈ K, jet (slopeGraph G) z ∈ f.dom := by
  let L (a : X × X) := slopeTime x y k 0 (0,a)
  let G (a : X × X) := F + L a
  have hj : ContDiff ℝ ∞ (Function.uncurry (fun a => slopeGraph (G a))) :=
    ((hF.smooth.comp contDiff_snd).add
      ((slopeTime_joint x y k 0).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))).prodMk
      contDiff_snd
  have hjet : Continuous (fun a : (X × X) × X => jet (slopeGraph (G a.1)) a.2) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have h := hj.contDiffAt (x := a)
    exact (h.prodMk (smooth_fderiv (Y := fun b => slopeGraph (G b)) h)).continuousAt
  have hadm : ∀ᶠ a in 𝓝 ((0,0) : X × X), ∀ z ∈ K, jet (slopeGraph (G a)) z ∈ f.dom := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    apply hjet.continuousAt.eventually
    apply f.isOpen.mem_nhds
    have h0 : G (0,0) = F := by
      unfold G L
      rw [slopeTime_zero]
      exact add_zero F
    change jet (slopeGraph (G (0,0))) z ∈ f.dom
    rw [h0]
    exact hdom z hz
  filter_upwards [hadm] with a ha
  have hL : SlopeRealizes (L a) x y 0 0 a.1 a.2 := slopeTime_realizes hk 0 (0,a)
  refine ⟨G a, ⟨hF.smooth.add hL.smooth, ?_, ?_, ?_, ?_, ?_⟩, ha⟩
  · exact fun i => (hF.periodic i).add (hL.periodic i)
  · simp only [G, Pi.add_apply, hF.left, hL.left, add_zero]
  · simp only [G, Pi.add_apply, hF.right, hL.right, add_zero]
  · intro v
    unfold G
    rw [fderiv_add (hF.smooth.differentiable (by simp) x)
      (hL.smooth.differentiable (by simp) x), ContinuousLinearMap.add_apply, hF.slope_left,
      hL.slope_left, zero_dotProduct, zero_add]
  · intro v
    unfold G
    rw [fderiv_add (hF.smooth.differentiable (by simp) y)
      (hL.smooth.differentiable (by simp) y), ContinuousLinearMap.add_apply, hF.slope_right,
      hL.slope_right, zero_dotProduct, zero_add]

#print axioms tube
#print axioms perturb

end ConeGraph
end ADM.Slice
