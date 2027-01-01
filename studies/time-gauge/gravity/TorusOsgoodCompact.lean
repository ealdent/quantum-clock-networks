import TorusOsgoodReadout

/-! # Energy control of continuous observables on a compact image -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

variable {K : Type*} [TopologicalSpace K] [T2Space K] {B : Set K} {F U : K → ℝ}

/-- An energy zero set may be an entire orbit. Only the loss has to vanish there. -/
theorem compact_modulus (hk : IsCompact B) (hf : ContinuousOn F B) (hu : ContinuousOn U B)
    (hn : ∀ x ∈ B, 0 ≤ F x) (hz : ∀ x ∈ B, F x = 0 → U x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B, F x < δ → |U x| ≤ ε := by
  let S := {x ∈ B | ε ≤ |U x|}
  have hs : IsCompact S := hk.of_isClosed_subset
    (hu.abs.preimage_isClosed_of_isClosed hk.isClosed (isClosed_Ici (a:=ε))) inter_subset_left
  by_cases e : S.Nonempty
  · obtain ⟨y,hy,hm⟩ := hs.exists_isMinOn e (hf.mono fun _ h => h.1)
    have hp : 0 < F y := by
      refine lt_of_le_of_ne (hn y hy.1) fun z => ?_
      have h := hy.2
      rw [hz y hy.1 z.symm,abs_zero] at h
      exact hε.not_ge h
    exact ⟨F y,hp,fun x hx he => le_of_not_gt fun h => he.not_ge (hm ⟨hx,h.le⟩)⟩
  exact ⟨1,one_pos,fun x hx _ => le_of_not_gt fun h => e ⟨x,hx,h.le⟩⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {L : Filter ι} {μ : ι → ℝ → Law Ω}
  {f : ι → ℝ → Ω → ℝ} {z : ι → ℝ → Ω → K}

/-- Time can be included in the compact image. The lower bound F may be a
squared distance to an orbit, dominated by the energy test f. -/
theorem compact_readout (he : UniformZero L T (fun j => meanTime (μ j) (f j)))
    (hk : IsCompact B) (hf : ContinuousOn F B) (hu : ContinuousOn U B)
    (hn : ∀ x ∈ B, 0 ≤ F x) (hz : ∀ x ∈ B, F x = 0 → U x = 0)
    (h : ∀ᶠ j in L, ∀ t, |t| ≤ T → (μ j t).Admissible (f j t) ∧
      (μ j t).Admissible (U ∘ z j t) ∧ ∀ p, z j t p ∈ B ∧ F (z j t p) ≤ f j t p) :
    UniformZero L T (fun j t => (μ j t).mean (U ∘ z j t)) := by
  obtain ⟨M,hM⟩ := hk.bddAbove_image hu.abs
  refine readout_limit (u := fun j t => U ∘ z j t) he (le_max_left 0 M) ?_ ?_
  · filter_upwards [h] with j hj t ht
    obtain ⟨ha,hb,hc⟩ := hj t ht
    exact ⟨ha,hb,fun p => (hn _ (hc p).1).trans (hc p).2,fun p =>
      (hM ⟨_,(hc p).1,rfl⟩).trans (le_max_right _ _)⟩
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := compact_modulus hk hf hu hn hz ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with j hj t ht p hp
  exact hm _ ((hj t ht).2.2 p).1 (((hj t ht).2.2 p).2.trans_lt hp)

#print axioms compact_modulus
#print axioms compact_readout
end ADM.Quantum.Osgood
