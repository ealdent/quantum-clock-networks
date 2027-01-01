import SliceContinuousGeometryWindow
import SliceContinuousGeometryFinite
import SliceContinuousMeterBound

/-! # Exact link to the ordered defect for readouts with finitely many outcomes -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ} {t : ℝ} {f : Frame}

variable {ι E : Type} [Fintype ι] [CompactSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : ι → Op E}

theorem Tilt.Realizes.readout_residual (hr : r.Realizes F z e l) (σ : ι → Ω)
    (D : Readout Ω E) (hD : ∀ u : C(Ω,ℝ), D.avg u =
       Cone.weighted Finset.univ P (fun i => u (σ i))) (i₀ : ι) (h : ℝ) (v : E) :
    (r.t:ℂ)^2 • (∑ k, (l (TorusSpace.axis k):ℂ) •
      Accuracy.residual (hr.test σ i₀ k) P i₀ h v) =
      (h:ℂ)^2 • D.defect r.f r.g v := by
  have ht : ∑ i, P i = 1 := by
    simpa only [D.one,Cone.weighted,ContinuousMap.one_apply,Complex.ofReal_one,one_smul]
      using (hD 1).symm
  rw [hr.residual σ ht,Readout.defect,hD,hD,hD]
  rfl

#print axioms Tilt.Realizes.readout_residual
end ADM.Slice.ContinuousMeter
