import SlicePlotDeform

/-! # First variations of arbitrary smooth plots survive a lapse and shift deformation -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped ContDiff Topology
set_option maxHeartbeats 700000

variable {f : Frame} {S : Finset X} {N : X → ℝ} {W : X → X}
variable {Y Z : ℝ → Surface} {p : ℝ} {x : X}

/-- The pointwise first variation of the deformation along a possibly nonlinear
plot uses only the value of the plot and the spatial first jet of its velocity. -/
theorem deform_deriv (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hg : jet (Y p) x ∈ f.dom) (N : X → ℝ) (W : X → X) :
    HasDerivAt (fun r => deform f N W (Y r) x)
      (N x • fderiv ℝ f.n (jet (Y p) x) (jet (fun y => deriv (fun r => Y r y) p) x) +
        fderiv ℝ (fun y => deriv (fun r => Y r y) p) x (W x)) p := by
  have hd := jet_deriv h
  have hn := ((f.smoothAt hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p hd
  have hw := (ContinuousLinearMap.apply ℝ V (W x)).hasFDerivAt.comp_hasDerivAt p hd.snd
  exact (hn.const_smul (N x)).add hw

/-- The pointwise velocity identity itself does not differentiate the fixed smearings. -/
theorem SameVelocity.deform_for (h : SameVelocity S Y Z) (hy : Plot S Y 0) (hz : Plot S Z 0)
    (he : Y 0 = Z 0) (hg : Good f S (Y 0)) (N : X → ℝ) (W : X → X) :
    SameVelocity S (ADM.Slice.deform f N W ∘ Y) (ADM.Slice.deform f N W ∘ Z) := by
  intro y hyS
  have hnear : ∀ᶠ z in 𝓝 y, (fun u => deriv (fun r => Y r u) 0) =ᶠ[𝓝 z]
      (fun u => deriv (fun r => Z r u) 0) :=
    eventually_eventually_nhds.mpr (h y hyS)
  filter_upwards [hy.along hyS, hz.along hyS, hg y hyS, hnear] with z hY hZ hdom hv
  have hdom' : jet (Z 0) z ∈ f.dom := he ▸ hdom.2
  have hj : jet (fun u => deriv (fun r => Y r u) 0) z =
      jet (fun u => deriv (fun r => Z r u) 0) z :=
    Prod.ext hv.self_of_nhds hv.fderiv_eq
  change deriv (fun r => ADM.Slice.deform f N W (Y r) z) 0 =
    deriv (fun r => ADM.Slice.deform f N W (Z r) z) 0
  rw [(deform_deriv hY hdom.2 N W).deriv, (deform_deriv hZ hdom' N W).deriv, he, hj,
    hv.fderiv_eq]

theorem SameVelocity.deform (h : SameVelocity S Y Z) (hy : Plot S Y 0) (hz : Plot S Z 0)
    (he : Y 0 = Z 0) (hg : Good f S (Y 0)) (_hn : Regular S ℝ N) (_hw : Regular S X W) :
    SameVelocity S (ADM.Slice.deform f N W ∘ Y) (ADM.Slice.deform f N W ∘ Z) :=
  h.deform_for hy hz he hg N W

#print axioms deform_deriv
#print axioms SameVelocity.deform

end ADM.Slice
