import SliceLocalFixed

/-! # Linear stability for each distinct geometry at the measured event -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalWeight
open Pair Cone
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {F : ι → Frame} {a : V} {s : ι → σ}

open scoped Classical in
omit [Fintype ι] in
theorem testRows (e : Finset (Accuracy.Test (fixedEvent F a))) :
    measurements (e.image relocate) = Accuracy.raw '' (↑e : Set (Accuracy.Test (fixedEvent F a))) := by
  ext x
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    exact ⟨T,hT,rfl⟩
  · rintro ⟨T,hT,rfl⟩
    exact ⟨_,Finset.mem_image_of_mem _ hT,rfl⟩

open scoped Classical in
omit [Fintype ι] in
theorem relocate_covers {e : Finset (Accuracy.Test (fixedEvent F a))} (he : Accuracy.Spans e) :
    Covers (e.image relocate) := by
  rintro ⟨⟨⟨b,J⟩,hz,k,m⟩,hb⟩
  change b = a at hb
  subst b
  rw [testRows]
  exact he ⟨(a,J),hz,k,m⟩

/-- Use the actual event-dependent generators in every reading.
The repaired measurement is local to a. No choice continuous in a is asserted. -/
theorem linear_at (hs : Function.Surjective s)
    (he : ∀ i j, s i = s j ↔ Matches F a i j) :
    ∃ (d : Finset (AtEvent F a)) (C : ℝ), d.card ≤ Fintype.card σ * (Fintype.card σ-1) ∧
      Covers d ∧ 1 ≤ C ∧ ∀ (D : Accuracy.Device ι) (i₀ : ι) (h δ : ℝ)
      (O : Observation F a D i₀ h), h ≠ 0 → 0 ≤ δ → O.Reads d δ →
      (∀ u v, u ≠ v → ‖Accuracy.grouped s D.effect u * Accuracy.grouped s D.effect v‖ ≤ C * δ) ∧
      ∃ Q : σ → Op D.H, Accuracy.SharpBlocks Q ∧
        (∀ u, ‖Q u - Accuracy.grouped s D.effect u‖ ≤ C * δ) ∧
        Accuracy.Refines (fixedEvent F a) s D Q (C * δ) := by
  classical
  obtain ⟨e,C,hc,hd,hC,hb⟩ := Accuracy.stable_groups hs
    (fun i j => (he i j).trans matches_iff)
  refine ⟨e.image relocate,C,Finset.card_image_le.trans hc,relocate_covers hd,hC,?_⟩
  intro D i₀ h δ O hh hδ ho
  have hf := (O.fits_iff hh hδ).mp ho
  rw [testRows] at hf
  exact hb D i₀ h δ hh hδ (hf.accurate i₀ h)

#print axioms testRows
#print axioms relocate_covers
#print axioms linear_at

end LocalWeight

end ADM.Slice
