import SliceAdmissibleReach

/-! # Commutation near one marked tangent suffices for all signed tests -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Pair Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  {U : Set Surface} {h : ℝ} {A : Surface}

theorem Reach.local_readings (hr : Reach U z) (H : SmoothFamily F)
    (hz : z ∈ Multi.common F) (hp : PairAt U F D) :
    ∃ S : Set C(Ω,ℝ), (∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g)) ∧
      ∀ᶠ L in 𝓝 z.2, ∀ μ : V →L[ℝ] ℝ, N F μ (z.1,L) ∈ S := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hr.commute H hz hp)
  let S : Set C(Ω,ℝ) :=
    {f | ∃ L ∈ Metric.ball z.2 δ, ∃ μ, f = N F μ (z.1,L)}
  refine ⟨S,?_,?_⟩
  · rintro _ ⟨L,hL,μ,rfl⟩ _ ⟨K,hK,ν,rfl⟩
    exact hd (a:=(L,K)) (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hL hK) μ ν
  · filter_upwards [Metric.ball_mem_nhds z.2 hδ] with L hl μ
    exact ⟨L,hl,μ,rfl⟩

def OnSite (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) : Prop :=
  ∀ A ∈ U, LawAt F D (jet A 0)

theorem Reach.laws (hr : Reach U z) (hl : OnSite U F D) :
    ∀ᶠ L in 𝓝 z.2, LawAt F D (z.1,L) := by
  filter_upwards [hr.access] with L h
  obtain ⟨T,hT,hz⟩ := h
  rw [← hz]
  exact hl _ hT

theorem Reach.tests (hr : Reach U z) (H : SmoothFamily F)
    (hz : z ∈ Multi.common F) (hp : PairAt U F D) (hl : OnSite U F D) (ξ₀ : Ω) :
    Signed.Tests D H hz ξ₀ := by
  obtain ⟨S,hc,hS⟩ := hr.local_readings H hz hp
  intro i j hij
  refine ⟨S,hc,?_⟩
  let a := Signed.axes i j
  have hi := Signed.axes_inj hij.ne
  have ht := (continuous_snd.tendsto z).comp (Signed.slant_tendsto z ((F ξ₀).n z) a)
  filter_upwards [ht.eventually hS,ht.eventually (hr.laws hl),
    Signed.graph_rows H hz ξ₀ a hi] with x hs h g
  refine ⟨?_,?_⟩
  · rw [g.reading]
    exact hs _
  · intro v w Y W hY hW
    rw [← g.mul hY hW]
    exact h _ _ _ _ _ (g.mixed hz hY) (g.right hz hY)
#print axioms Reach.local_readings
#print axioms Reach.laws
#print axioms Reach.tests

end LocalAction

end ADM.Slice
