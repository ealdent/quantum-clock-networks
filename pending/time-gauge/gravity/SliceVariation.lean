import SlicePlane

/-! # Joint smoothness and the two orders of variation -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

theorem Plot.point_deriv (h : Plot S Y 0) {x : X} (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => Y r y) (speed Y 0 y) 0 := by
  filter_upwards [h.along hx] with y hy
  have h' : ContDiffAt ℝ ∞ (fun r => Y r y) 0 :=
    hy.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  exact (h'.differentiableAt (by simp)).hasDerivAt

theorem Plot.affine (hy : Plot S Y 0) (hz : Plot S Z 0) (u : ℝ) :
    Plot S (fun r => ADM.Slice.line (Y r) (Z r) u) 0 :=
  hy.add (hz.smul (a:=fun _ => u) (Eventually.of_forall fun _ => contDiffAt_const))

theorem Plot.affine_speed (hy : Plot S Y 0) (hz : Plot S Z 0) (u : ℝ)
    {x : X} (hx : x ∈ S) :
    speed (fun r => ADM.Slice.line (Y r) (Z r) u) 0 =ᶠ[𝓝 x]
      (speed Y 0 + u • speed Z 0) := by
  filter_upwards [hy.point_deriv hx,hz.point_deriv hx] with y hd he
  exact (hd.add (he.const_smul u)).deriv

theorem SameVelocity.affine {Y' Z' : ℝ → Surface}
    (hy : Plot S Y 0) (hz : Plot S Z 0) (hy' : Plot S Y' 0) (hz' : Plot S Z' 0)
    (h : SameVelocity S Y Y') (k : SameVelocity S Z Z') (u : ℝ) :
    SameVelocity S (fun r => ADM.Slice.line (Y r) (Z r) u) (fun r => ADM.Slice.line (Y' r) (Z' r) u) := by
  intro x hx
  apply (hy.affine_speed hz u hx).trans
  apply EventuallyEq.trans _ (hy'.affine_speed hz' u hx).symm
  exact (h x hx).add ((k x hx).const_smul u)

theorem Test.vary_smooth (h : Test f S F)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y Z : P → Surface} {p : P} (hy : Plot S Y p) (hz : Plot S Z p)
    (hg : Good f S (Y p)) :
    ContDiffAt ℝ ∞ (fun r => vary F (Y r) (Z r)) p := by
  exact smooth_deriv_param (Y:=fun r s => F (line (Y r) (Z r) s))
    (h.smooth (hy.linePlot hz 0) (by simpa using hg))

theorem Test.swap (h : Test f S F) (hy : Plot S Y 0) (hz : Plot S Z 0)
    (hg : Good f S (Y 0)) :
    deriv (fun r => vary F (Y r) (Z r)) 0 =
    deriv (fun s => deriv (fun r => F (line (Y r) (Z r) s)) 0) 0 :=
  ADM.Slice.swap (H:=fun r s => F (line (Y r) (Z r) s))
    (h.smooth (hy.linePlot hz 0) (by simpa using hg))
#print axioms Plot.point_deriv
#print axioms Plot.affine
#print axioms Plot.affine_speed
#print axioms SameVelocity.affine
#print axioms Test.vary_smooth
#print axioms Test.swap

end ADM.Slice
