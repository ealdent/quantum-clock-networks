import SliceSamplingLimit

/-! # Approximation of the continuum section by finite parameter partitions -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {b : Direct.Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, MeasurableSpace (ι n)]
  [∀ n, MeasurableSingletonClass (ι n)]

theorem atom_limit_ae (ht : Direct.Symbolic b S T) (ψ : Shift.H)
    (tag : ∀ n, ℝ → ι n) (hm : ∀ n, Measurable (tag n)) (r : ∀ n, ι n → ℝ)
    (hc : ∀ᵐ η ∂volume, Tendsto (fun n => b.p (r n (tag n η))) atTop (𝓝 (b.p η)))
    (A : Surface) :
    Tendsto (fun n => (atom ht ψ (tag n) (hm n) (r n)).val A) atTop
      (𝓝 (((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩).val A)) := by
  obtain ⟨C,hC⟩ := ht.bounded A
  let z : ↥(Direct.bundleCore b S).D := ⟨ht.tensor ψ,ht.in_core ψ⟩
  refine packet_limit ψ (F := fun n η => T (b.p (r n (tag n η))) A)
    (G := fun η => T (b.p η) A) (fun n => atom_ae ht ψ (tag n) (hm n) (r n) A)
    ?_ ?_ (fun n η => hC (r n (tag n η))) hC
  · filter_upwards [(Direct.bundleCore b S).rep_ae z A] with η hη
    exact hη.trans (mul_comm (ψ η) (T (b.p η) A))
  filter_upwards [hc] with η hη
  exact (ht.cont A (b.p η) (b.inside η)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hη, Eventually.of_forall fun n => b.inside (r n (tag n η))⟩)

/-- The error tends to zero in the fiber norm at every surface. -/
theorem atom_limit (ht : Direct.Symbolic b S T) (ψ : Shift.H)
    (tag : ∀ n, ℝ → ι n) (hm : ∀ n, Measurable (tag n)) (r : ∀ n, ι n → ℝ)
    (hc : ∀ η, Tendsto (fun n => b.p (r n (tag n η))) atTop (𝓝 (b.p η)))
    (A : Surface) :
    Tendsto (fun n => (atom ht ψ (tag n) (hm n) (r n)).val A) atTop
      (𝓝 (((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩).val A)) :=
  atom_limit_ae ht ψ tag hm r (Eventually.of_forall hc) A

#print axioms atom_limit_ae
#print axioms atom_limit
end ADM.Slice.Sample
