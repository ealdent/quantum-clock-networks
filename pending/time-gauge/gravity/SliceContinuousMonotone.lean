import SliceContinuousEnergy
import SliceContinuousPartition

/-! # One ordered test suffices along a strongly monotone curve -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

theorem Readout.near_spectrum (h : Tracks f g a b L) (hε : ‖D.defect f g‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
    (⟪x,D.defect f f x⟫_ℂ).re ≤ L^2 * ‖D.avg f x - (t:ℂ) • x‖^2 + 2*ε * ‖x‖^2 := by
  obtain ⟨u,hu⟩ := h t ht
  rw [← D.cov_shift f f t t,D.variance_form,← D.shift_apply]
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [← D.cov_shift f g t u] at hε
  exact D.local_energy hε
    (fun ξ => by simpa only [ContinuousMeter.shift_apply] using (hu ξ).1)
    (fun ξ => by simpa only [ContinuousMeter.shift_apply] using (hu ξ).2) x

theorem Readout.tracking_bound (hab : a ≤ b) (hf : ∀ ξ, f ξ ∈ Icc a b)
    (h : Tracks f g a b L) (hε : ‖D.defect f g‖ ≤ ε) :
    ‖D.defect f f‖ ≤ 5 * (|L| * (b-a) + Real.sqrt (2*ε)) * Real.sqrt (2*ε) := by
  have he := (norm_nonneg _).trans hε
  have hu := Partition.form (D.self f) (D.location hab hf) hab (D.variance_self f)
    (D.variance_pos f) (sq_nonneg L) (by positivity : 0 ≤ 2*ε) (D.near_spectrum h hε)
  rwa [Real.sqrt_sq_eq_abs] at hu

/-- Exact multiplication against one strongly monotone reading implies
exact multiplication against every continuous reading of the same device. -/
theorem Readout.single_pair (hab : a ≤ b) (hf : ∀ ξ, f ξ ∈ Icc a b)
    (h : Tracks f g a b L) (he : D.avg (f*g) = D.avg f * D.avg g) :
    ∀ p : C(Ω,ℝ), D.avg (f*p) = D.avg f * D.avg p ∧ Commute (D.avg f) (D.avg p) := by
  have hz : D.defect f g = 0 := sub_eq_zero.mpr he
  have hu := D.tracking_bound hab hf h (ε:=0) (by rw [hz,norm_zero])
  have hv : D.defect f f = 0 := by simpa using hu
  have hx := sub_eq_zero.mp hv
  intro p
  exact ⟨D.multiplicative hx p,D.commute hx p⟩
#print axioms Readout.near_spectrum
#print axioms Readout.tracking_bound
#print axioms Readout.single_pair

end ContinuousMeter

end ADM.Slice
