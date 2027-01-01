import SliceFluxMarkedMarks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Joint smoothness of a genuine inverse family on the periodic cover -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

open DiffJet.Three (Inverse path_diffeo)

/-- A choice away from the origin has no influence on any result below. -/
def undo (V : Vec R) (s : ℝ) : Vec R := by
  classical
  exact if h : ∃ d, Inverse (s • V) d then h.choose else 0

theorem undo_inverse (V : Vec R) :
    ∀ᶠ s : ℝ in 𝓝 0, Inverse (s • V) (undo V s) := by
  filter_upwards [path_diffeo V] with s hs
  rw [undo,dif_pos hs]
  exact hs.choose_spec

private def forward (V : Vec R) (p : Joint) : Joint :=
  (p.1, p.2 + p.1 • valueAt V p.2)

private theorem forward_deriv (V : Vec R) (x : Point) :
    ∃ L : Joint ≃L[ℝ] Joint, HasFDerivAt (forward V) (L : Joint →L[ℝ] Joint) ((0:ℝ),x) := by
  let e := ContinuousLinearMap.fst ℝ ℝ Point
  let f := ContinuousLinearMap.snd ℝ ℝ Point
  let g := e.smulRight (valueAt V x)
  have hi : (e.prod (f + g)).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := e.prod (f - g))
    · apply ContinuousLinearMap.ext
      intro y
      change (y.1,y.2 - y.1 • valueAt V x + y.1 • valueAt V x) = y
      rw [sub_add_cancel]
    · apply ContinuousLinearMap.ext
      intro y
      change (y.1,y.2 + y.1 • valueAt V x - y.1 • valueAt V x) = y
      rw [add_sub_cancel_right]
  obtain ⟨L,hL⟩ := hi
  refine ⟨L,?_⟩
  rw [hL]
  have h1 : HasFDerivAt Prod.fst e ((0:ℝ),x) := hasFDerivAt_fst
  have h2 : HasFDerivAt Prod.snd f ((0:ℝ),x) := hasFDerivAt_snd
  have hv := (((DiffJet.Three.vector_smooth V).comp (contDiff_snd (E := ℝ))).differentiable
    (by simp) ((0:ℝ),x)).hasFDerivAt
  have hd := h1.fun_smul hv
  simp only [_root_.zero_smul,zero_add] at hd
  exact h1.prodMk (h2.add hd)

/-- The pointwise inverses are smooth jointly in time and position near the initial graph.
Use the local inverse theorem on (s,x) ↦ (s,x+sV(x)) and uniqueness near each mark. -/
theorem smooth_undo (V : Vec R) (x : Point) :
    ContDiffAt ℝ ∞ (fun p : Joint => mark (undo V p.1) p.2) ((0:ℝ),x) := by
  let g := fun p : Joint => (p.1,mark (undo V p.1) p.2)
  have hf : ContDiffAt ℝ ∞ (forward V) ((0:ℝ),x) :=
    (contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul
      ((DiffJet.Three.vector_smooth V).comp contDiff_snd)))).contDiffAt
  have hleft : ∀ᶠ p : Joint in 𝓝 ((0:ℝ),x), g (forward V p) = p := by
    have ht : Tendsto Prod.fst (𝓝 ((0:ℝ),x)) (𝓝 0) := continuousAt_fst
    filter_upwards [ht.eventually (undo_inverse V)] with p hp
    have hh := congrFun hp.left p.2
    rw [DiffJet.Three.lift_path] at hh
    exact Prod.ext rfl hh
  obtain ⟨L,hL⟩ := forward_deriv V x
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hs := hf.hasStrictFDerivAt' hL h1
  have hi : ContDiffAt ℝ ∞ (hs.localInverse _ _ _) (forward V ((0:ℝ),x)) := by
    apply (hs.toOpenPartialHomeomorph _).contDiffAt_symm (f₀' := L)
      hs.image_mem_toOpenPartialHomeomorph_target
    · rw [← hs.localInverse_def,hs.localInverse_apply_image]
      exact hL
    · rw [← hs.localInverse_def,hs.localInverse_apply_image]
      exact hf
  have hr : ContDiffAt ℝ ∞ g (forward V ((0:ℝ),x)) :=
    hi.congr_of_eventuallyEq (hs.localInverse_unique hleft)
  have he : forward V ((0:ℝ),x) = ((0:ℝ),x) := by
    simp [forward]
  rw [he] at hr
  exact hr.snd

#print axioms undo_inverse
#print axioms smooth_undo
end ADM.Slice.GraphFlux.ProperNormal
