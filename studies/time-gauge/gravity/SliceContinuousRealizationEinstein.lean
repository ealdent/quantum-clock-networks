import SliceContinuousRealizationSpectrum
import SliceDirectEinstein
import SliceMesh

/-! # A nontrivial spectral interval of the actual Einstein shear -/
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

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment)
variable {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} (b : Gauge u) (q : Launch u a j p T ε γ)

abbrev family := atlasBundle b (segment q) q.duration

def shearSignal : C(Band (family b q),ℝ) :=
  ⟨fun ξ => ADM.Slice.Mesh.symbol q ξ.val,
    (ADM.Slice.Mesh.symbol_continuous q).comp continuous_subtype_val⟩

theorem onto : Function.Surjective (index (family b q)) := by
  intro ξ
  refine ⟨ξ.val,Subtype.ext ?_⟩
  exact Fiber.clipped_eq (abs_le.mpr ξ.property)

theorem shear_eq :
    (instrument (family b q)).avg (shearSignal b q) = Family.shear q 0 := by
  refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
  filter_upwards [readout_ae (index_cont (family b q)) (shearSignal b q) ψ,
    ADM.Slice.Mesh.shear_ae q ψ] with r hr ht
  change (readout (index_cont (family b q))).avg (shearSignal b q) ψ r = Family.shear q 0 ψ r
  rw [hr,ht]
  have he : Family.cut T (Family.index T r) = Family.cut T r := by
    simpa only [zero_add] using Family.cut_index q.duration
      (show |(0:ℝ)| ≤ T/2 by rw [abs_zero];exact (half_pos q.duration).le) r
  change (Signal.value u a T γ j (Family.cut T (Family.index T r)):ℂ) * ψ r =
    (Signal.value u a T γ j (Family.cut T r):ℂ) * ψ r
  rw [he]

theorem shear_spectrum :
    spectrum ℝ (Family.shear q 0) = Set.range (shearSignal b q) := by
  rw [← shear_eq b q]
  exact spectrum_eq (index_cont _) (onto b q) _

include b in
theorem shear_interval :
    ∃ α β : ℝ, α < β ∧ Set.Icc α β ⊆ spectrum ℝ (Family.shear q 0) := by
  have hT := q.duration
  have h₁ : |(0:ℝ)| ≤ T := by simpa using hT.le
  have h₂ : |T/2| ≤ T := by rw [abs_of_pos (half_pos hT)]; linarith
  refine ⟨_,_,Signal.value_strict q h₁ h₂ (half_pos hT),?_⟩
  rw [shear_spectrum b q]
  intro x hx
  obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc (half_pos hT).le
    (Signal.value_cont q).continuousOn hx
  have hs : |r| ≤ T/2 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hk : r ∈ (family b q).K := abs_le.mp (show |r| ≤ 2*T by linarith)
  exact ⟨⟨r,hk⟩,congrArg (Signal.value u a T γ j) (Family.cut_eq hT hs)⟩

#print axioms onto
#print axioms shear_eq
#print axioms shear_spectrum
#print axioms shear_interval
end Integral
end Realization
end ADM.Slice.ContinuousMeter
