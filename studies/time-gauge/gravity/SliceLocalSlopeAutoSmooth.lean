import SliceLocalSlopeAutoRecover
import SliceLocalSlopeAutoSample

/-! # Smooth vector orbits forced by invariance of the common test domain -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
variable {z : Jet}
namespace Auto
variable {f g : Frame} {a : Sensor}

/-- The classical scalar multiplying the operator can be differentiated
on the entire parameter plot without differentiating the coefficient. -/
theorem factor_smooth {l : Cov} {e : V} (hz : z ∈ Multi.common F)
    (a : Sensor) (h : ℝ) :
    ContDiffAt ℝ ∞ (fun w => factor F h a (bend l e w)) z := by
  have hs (i : Bool) : ContDiffAt ℝ ∞ (fun w => a (normalJet (F i) (bend l e w))) z := by
    have hy := (bend_plot l e z).deform (bend_good (hz i) l e)
      (regular_one site) (regular_zero site)
    have h₀ : (0:X) ∈ site := by simp [site]
    exact a.contDiff.contDiffAt.comp z
      ((hy.apply h₀).prodMk (smooth_fderiv_param (hy.joint h₀)))
  have hr := (hs false).sub (hs true)
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr)

end Auto
open Auto (Sensor bend normalJet factor)

theorem Acts.smooth_power (ha : Acts F i₀ h Q B k K L) (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (n : ℕ) (v : E) :
    ContDiffAt ℝ ∞ (fun w => (Q w ^ n) v) z := by
  let e := (F false).n z
  obtain ⟨l,a,ha'⟩ := Auto.distinguish (hz false) (hz true) hd
  let R := bend l e
  have hg : Good (Multi.chart F i₀) site (R z) :=
    Auto.bend_good (f:=Multi.chart F i₀) hz l e
  have hy : Plot site R z := Auto.bend_plot l e z
  have hf : factor F h a (R z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh))
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ha'))
  have hs : ContDiffAt ℝ ∞ (fun w => factor F h a (R w)) z :=
    Auto.factor_smooth hz a h
  have ht : Test (Multi.chart F i₀) site (Auto.iterate K h a n v).val :=
    (Auto.iterate K h a n v).property
  have hu : ContDiffAt ℝ ∞ (fun w => (factor F h a (R w) ^ n)⁻¹ •
      (Auto.iterate K h a n v).val (R w)) z :=
    (isBoundedBilinearMap_smul (𝕜:=ℝ) (𝕜':=ℂ) (E:=E)).contDiff.comp₂_contDiffAt
      ((hs.pow n).inv (pow_ne_zero _ hf)) (ht.smooth hy hg)
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hy.eventually_good hg,hs.continuousAt.eventually (eventually_ne_nhds hf)]
    with w hw hne
  rw [Auto.iterate_eq ha hw,show jet (R w) 0 = w from Auto.bend_origin _ _ _,
    inv_smul_smul₀ (pow_ne_zero n hne)]

theorem Acts.smooth_weight (ha : Acts F i₀ h Q B k K L) (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (v : E) : ContDiffAt ℝ ∞ (fun w => Q w v) z := by
  simpa only [pow_one] using ha.smooth_power hz hd hh 1 v

theorem Acts.smooth_defect (ha : Acts F i₀ h Q B k K L) (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (v : E) :
    ContDiffAt ℝ ∞ (fun w => (Q w - Q w * Q w) v) z := by
  simpa only [pow_two,ContinuousLinearMap.sub_apply] using
    (ha.smooth_weight hz hd hh v).sub (ha.smooth_power hz hd hh 2 v)

#print axioms Acts.smooth_power
#print axioms Acts.smooth_weight
#print axioms Acts.smooth_defect
end ADM.Slice.Local.Slope
