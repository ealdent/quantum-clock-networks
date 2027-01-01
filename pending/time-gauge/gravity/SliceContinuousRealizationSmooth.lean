import SliceContinuousRealizationDirect

/-! # Every direct bundle supplies a smooth compact family -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral

theorem smooth (b : Bundle) : SmoothFamily (frames b) := by
  let J (p : Band b × Jet) : ℝ × Jet := (p.1.val,p.2)
  let M (p : ℝ × Jet) : V := (b.F p.1).n p.2
  let U : Set (Band b × Jet) := Set.univ ×ˢ Multi.common (frames b)
  have hc : Continuous J := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hj (p : Band b × Jet) (hp : p ∈ U) : J p ∈ Family.joint b.F := hp.2 p.1
  have hd (p : Band b × Jet) (hp : p ∈ U) : ContDiffAt ℝ ∞ M (J p) :=
    b.smooth.contDiffAt (b.opens.mem_nhds (hj p hp))
  refine ⟨?_,?_,?_⟩
  · have he : Multi.common (frames b) = b.patch.dom := by
      ext z
      exact ⟨fun hz ξ hξ => hz ⟨ξ,hξ⟩,fun hz ξ => hz _ ξ.property⟩
    rw [he]
    exact b.patch.isOpen
  · exact fun p hp => ((hd p hp).continuousAt.comp hc.continuousAt).continuousWithinAt
  · let Y : (ℝ × Jet →L[ℝ] V) → Jet →L[ℝ] V :=
      fun A => A.comp (ContinuousLinearMap.inr ℝ ℝ Jet)
    have hy : Continuous Y := by unfold Y; fun_prop
    have hy' : ContinuousOn (fun p => Y (fderiv ℝ M (J p))) U := fun p hp =>
      (hy.continuousAt.comp (((hd p hp).fderiv_right
        (m:=∞) (by simp)).continuousAt.comp hc.continuousAt)).continuousWithinAt
    refine hy'.congr ?_
    intro p hp
    exact (((hd p hp).differentiableAt (by simp)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right p.1.val p.2)).fderiv

#print axioms smooth
end Integral
end Realization
end ADM.Slice.ContinuousMeter
