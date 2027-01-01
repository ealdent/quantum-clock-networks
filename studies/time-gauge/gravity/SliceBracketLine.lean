import SliceNormal
import SliceDeform

/-! # Actual first variations of a lapse and shift deformation -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {f : Frame} {E U : Surface} {N M : X → ℝ} {S T : X → X} {x : X}
namespace Deformation

/-- The jet depends linearly on a prescribed surface direction at the
evaluation point. The two surfaces need only be differentiable there. -/
theorem jet_line (he : DifferentiableAt ℝ E x) (hu : DifferentiableAt ℝ U x) (r : ℝ) :
    jet (line E U r) x = jet E x + r • jet U x := by
  apply Prod.ext
  · rfl
  · change fderiv ℝ (E + r • U) x = fderiv ℝ E x + r • fderiv ℝ U x
    rw [fderiv_add he (hu.const_smul r),fderiv_const_smul hu]

theorem jet_line_deriv (he : DifferentiableAt ℝ E x) (hu : DifferentiableAt ℝ U x) :
    HasDerivAt (fun r => jet (line E U r) x) (jet U x) 0 := by
  simp_rw [jet_line he hu]
  simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (jet U x)).const_add (jet E x)

/-- Differentiation with respect to the surface, holding both smearings fixed. -/
theorem deform_line (he : DifferentiableAt ℝ E x) (hz : jet E x ∈ f.dom)
    (hu : DifferentiableAt ℝ U x) (N : X → ℝ) (S : X → X) :
    HasDerivAt (fun r => deform f N S (line E U r) x)
      (N x • fderiv ℝ f.n (jet E x) (jet U x) + fderiv ℝ U x (S x)) 0 := by
  have hd := jet_line_deriv he hu
  have hn := ((f.smoothAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  have hs : HasDerivAt (fun r => fderiv ℝ (line E U r) x (S x)) (fderiv ℝ U x (S x)) 0 := by
    have heq (r : ℝ) : fderiv ℝ (line E U r) x = fderiv ℝ E x + r • fderiv ℝ U x :=
      congrArg Prod.snd (jet_line he hu r)
    simp_rw [heq,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ U x (S x))).const_add (fderiv ℝ E x (S x))
  exact (hn.const_smul (N x)).add hs

theorem dE (he : ContDiffAt ℝ ∞ E x) : DifferentiableAt ℝ (fderiv ℝ E) x :=
  (he.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)

theorem dJet (he : ContDiffAt ℝ ∞ E x) : DifferentiableAt ℝ (jet E) x :=
  (he.differentiableAt (by simp)).prodMk (dE he)

theorem dNormal (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom) :
    DifferentiableAt ℝ (f.n ∘ jet E) x :=
  ((f.smoothAt hz).differentiableAt (by simp)).comp x (dJet he)

theorem dDeform (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hn : DifferentiableAt ℝ N x) (hs : DifferentiableAt ℝ S x) :
    DifferentiableAt ℝ (deform f N S E) x :=
  (hn.smul (dNormal he hz)).add ((dE he).clm_apply hs)

/-- The spatial derivative of a deformed surface retains a second spatial
derivative of the embedding. -/
theorem deform_spatial (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hn : DifferentiableAt ℝ N x) (hs : DifferentiableAt ℝ S x) (u : X) :
    fderiv ℝ (deform f N S E) x u =
      N x • fderiv ℝ (f.n ∘ jet E) x u + fderiv ℝ N x u • f.n (jet E x) +
      (fderiv ℝ E x (fderiv ℝ S x u) + fderiv ℝ (fderiv ℝ E) x u (S x)) := by
  change fderiv ℝ ((N • (f.n ∘ jet E)) + fun y => fderiv ℝ E y (S y)) x u = _
  rw [fderiv_add (hn.smul (dNormal he hz)) ((dE he).clm_apply hs),
      fderiv_smul hn (dNormal he hz),fderiv_clm_apply (dE he) hs]
  rfl

end Deformation

#print axioms Deformation.jet_line
#print axioms Deformation.deform_line
#print axioms Deformation.deform_spatial
end ADM.Slice
