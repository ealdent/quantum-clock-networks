import SliceEventsCommuteJets

/-! # From nearby slope tests to commutation of the two local metric algebras -/
noncomputable section
namespace ADM.Slice.Events
open Pair ContinuousMeter Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {D : Readout Ω E} {z w : Jet} {B : Op E}

variable {F' : Ω → Frame} {D₁ D₂ : Readout Ω E}

theorem commute_fixed (H : SmoothFamily F) (hz : z ∈ Multi.common F)
    (hs : SharpAt D F z)
    (hc : ∀ᶠ L in 𝓝 z.2, ∀ μ : V →L[ℝ] ℝ, Commute B (D.avg (N F μ (z.1,L))))
    {f : C(Ω,ℝ)} (hf : LocalAt F z f) : Commute B (D.avg f) := by
  suffices h : f ∈ central D B from h.2
  apply closed_fibers (central D B) (central_closed D B)
  intro ξ η he
  apply hf
  refine metric_normal H hz (fun μ => he _ ?_) (fun μ L => he _ ?_)
  · exact ⟨hs _ (normal_local H hz μ),hc.self_of_nhds μ⟩
  · exact ⟨hs _ (tangent_local H hz μ L),tangent_commute H hz hc μ L⟩

/-- An iterated neighborhood suffices. The second slope radius may depend
on the first slope and even on the first covector. -/
theorem commute_iterated (H : SmoothFamily F) (H' : SmoothFamily F')
    (hz : z ∈ Multi.common F) (hw : w ∈ Multi.common F')
    (hs : SharpAt D₁ F z) (ht : SharpAt D₂ F' w)
    (hc : ∀ᶠ L in 𝓝 z.2, ∀ μ : V →L[ℝ] ℝ, ∀ᶠ M in 𝓝 w.2, ∀ ν : V →L[ℝ] ℝ,
      Commute (D₁.avg (N F μ (z.1,L))) (D₂.avg (N F' ν (w.1,M))))
    {f g : C(Ω,ℝ)} (hf : LocalAt F z f) (hg : LocalAt F' w g) :
    Commute (D₁.avg f) (D₂.avg g) := by
  apply Commute.symm
  refine commute_fixed H hz hs ?_ hf
  filter_upwards [hc] with L hL μ
  exact (commute_fixed H' hw ht (hL μ) hg).symm

/-- Fixed readouts for each event. Only the two central jets need be sharp.
The two readouts need not agree or be related by dynamics. -/
theorem commute (H : SmoothFamily F) (hz : z ∈ Multi.common F) (hw : w ∈ Multi.common F)
    (hs : SharpAt D₁ F z) (ht : SharpAt D₂ F w)
    (hc : ∀ᶠ p in 𝓝 (z.2,w.2), ∀ μ ν : V →L[ℝ] ℝ,
      Commute (D₁.avg (N F μ (z.1,p.1))) (D₂.avg (N F ν (w.1,p.2))))
    {f g : C(Ω,ℝ)} (hf : LocalAt F z f) (hg : LocalAt F w g) :
    Commute (D₁.avg f) (D₂.avg g) := by
  rw [nhds_prod_eq] at hc
  exact commute_iterated H H hz hw hs ht
    (hc.curry.mono fun _ hL μ => hL.mono fun _ hM => hM μ) hf hg

#print axioms commute_fixed
#print axioms commute_iterated
#print axioms commute
end ADM.Slice.Events
