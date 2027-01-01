import SliceBracketLine

/-! # The hypersurface-deformation bracket as an identity of actual pointwise derivatives -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {f : Frame} {E U : Surface} {N M : X → ℝ} {S T : X → X} {x : X}
namespace Deformation

private theorem two_smooth : minSmoothness ℝ 2 ≤ ∞ := by
  simp
  exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

private theorem jet_spatial (he : ContDiffAt ℝ ∞ E x) (u : X) :
    fderiv ℝ (jet E) x u = (fderiv ℝ E x u,fderiv ℝ (fderiv ℝ E) x u) := by
  have hh := ((he.differentiableAt (by simp)).hasFDerivAt.prodMk (dE he).hasFDerivAt).fderiv
  unfold jet
  rw [hh]
  rfl

/-- Moving the immersion by lapse N and shift S differentiates its spatial
differential in four pieces: normal transport, tangential transport, tilt,
and a change of spatial coordinates. -/
theorem split_jet (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hn : DifferentiableAt ℝ N x) (hs : DifferentiableAt ℝ S x) :
    jet (deform f N S E) x =
      N x • jet (f.n ∘ jet E) x + fderiv ℝ (jet E) x (S x) +
      (0,(fderiv ℝ N x).smulRight (f.n (jet E x))) +
      (0,(fderiv ℝ E x).comp (fderiv ℝ S x)) := by
  rw [jet_spatial he]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,add_zero]; rfl
  · apply ContinuousLinearMap.ext
    intro u
    simp only [Prod.snd_add,Prod.smul_snd,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,jet]
    rw [deform_spatial he hz hn hs,he.isSymmSndFDerivAt two_smooth u (S x)]
    simp only [jet]
    module

/-- The derivative of the normal along a lapse-shift deformation. Any
event-dependence of the normal remains in the first two terms. -/
theorem normal_variation (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hn : DifferentiableAt ℝ N x) (hs : DifferentiableAt ℝ S x) :
    fderiv ℝ f.n (jet E x) (jet (deform f N S E) x) =
      N x • fderiv ℝ f.n (jet E x) (jet (f.n ∘ jet E) x) +
      fderiv ℝ (f.n ∘ jet E) x (S x) +
      fderiv ℝ E x (f.up (jet E x) (fderiv ℝ N x)) := by
  rw [split_jet he hz hn hs,map_add,map_add,map_add,map_smul,f.dn_tilt hz]
  have hr : fderiv ℝ f.n (jet E x) (0,(fderiv ℝ E x).comp (fderiv ℝ S x)) = 0 :=
    f.dn_reparam hz _
  rw [hr,add_zero,
    fderiv_comp x ((f.smoothAt hz).differentiableAt (by simp)) (dJet he)]
  rfl

end Deformation
open Deformation

/-- The commutator convention is the derivative of (N,S) in direction
(M,T) minus the derivative of (M,T) in direction (N,S). -/
theorem deform_bracket (he : ContDiffAt ℝ ∞ E x) (hz : jet E x ∈ f.dom)
    (hn : ContDiffAt ℝ ∞ N x) (hs : ContDiffAt ℝ ∞ S x)
    (hm : ContDiffAt ℝ ∞ M x) (ht : ContDiffAt ℝ ∞ T x) :
    deriv (fun r => deform f N S (line E (deform f M T E) r) x) 0 -
    deriv (fun r => deform f M T (line E (deform f N S E) r) x) 0 =
      compose f N S M T E x := by
  have de := he.differentiableAt (by simp)
  have dn := hn.differentiableAt (by simp)
  have ds := hs.differentiableAt (by simp)
  have dm := hm.differentiableAt (by simp)
  have dt := ht.differentiableAt (by simp)
  rw [(deform_line de hz (dDeform he hz dm dt) N S).deriv,
      (deform_line de hz (dDeform he hz dn ds) M T).deriv,
      normal_variation he hz dm dt,normal_variation he hz dn ds,
      deform_spatial he hz dm dt,deform_spatial he hz dn ds,
      he.isSymmSndFDerivAt two_smooth (S x) (T x)]
  simp only [compose,deform,lapseBracket,shiftBracket,map_sub,map_add,map_smul]
  module

#print axioms Deformation.split_jet
#print axioms Deformation.normal_variation
#print axioms deform_bracket
end ADM.Slice
