import SliceEventsLimitWeak

/-! # Paired and marked tests at nearby tangent planes over a single event -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout N SmoothFamily)
open LocalAction (LawAt)
open LocalAction.Torus (Deck EU Periodic)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {z : Jet} {x : X} {A : Surface} {δ : Deck} {h : ℝ}

/-- The first jet including its base event is exactly fixed along the
ripple sequence. Only the second operator passes to a weak limit. -/
theorem Paired.near_commute (p : Paired (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hh : h ≠ 0) (ha : A ∈ EU F δ) (x : X)
    (hw : SlopeWeak F D (jet A x)) :
    ∀ᶠ L in 𝓝 (((jet A x).2,(jet A x).2) : J × J), ∀ μ ν : V →L[ℝ] ℝ,
      Commute ((D (A x)).avg (N F μ (A x,L.1))) ((D (A x)).avg (N F ν (A x,L.2))) := by
  let z := jet A x
  have he : Tendsto (fun L : J × J => (z.1,L.2))
      (𝓝 (z.2,z.2)) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (z.2,z.2))
  have hz : z ∈ Multi.common F := (EU.data H hper).common A ha x
  filter_upwards [EU.approach H hper ha x,he.eventually (H.open_common.eventually_mem hz),
    (continuous_snd.tendsto (z.2,z.2)).eventually hw] with L hl hL hwL μ ν
  obtain ⟨T,hT,ht⟩ := hl
  refine commute_weak (l := (atTop : Filter ℕ)) (X := fun k => (D (T k (Endpoint.TwoSite.Ripple.next x k))).avg
    (N F ν (jet (T k) (Endpoint.TwoSite.Ripple.next x k)))) ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have hk := p.commute_at (EU.data H hper) H hh (hT k).1 (hT k).2.1 μ ν
    have hE : T k x = A x := congrArg Prod.fst (hT k).2.2
    rwa [hE,(hT k).2.2] at hk
  · exact fun v w => weak_normal H hL ht ν v w (hwL ν v w)

/-- Collect all nearby fixed-event normal rows in one commuting set. -/
theorem Paired.near_readings (p : Paired (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hh : h ≠ 0) (ha : A ∈ EU F δ) (x : X)
    (hw : SlopeWeak F D (jet A x)) :
    ∃ S : Set C(Ω,ℝ), (∀ f ∈ S, ∀ g ∈ S,
      Commute ((D (A x)).avg f) ((D (A x)).avg g)) ∧
      ∀ᶠ L in 𝓝 (jet A x).2, ∀ μ : V →L[ℝ] ℝ, N F μ (A x,L) ∈ S := by
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (p.near_commute H hper hh ha x hw)
  let S : Set C(Ω,ℝ) := {f | ∃ L ∈ Metric.ball (jet A x).2 r, ∃ μ, f = N F μ (A x,L)}
  refine ⟨S,?_,?_⟩
  · rintro _ ⟨L,hL,μ,rfl⟩ _ ⟨K,hK,ν,rfl⟩
    exact hd (a:=(L,K)) (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hL hK) μ ν
  · filter_upwards [Metric.ball_mem_nhds (jet A x).2 hr] with L hl μ
    exact ⟨L,hl,μ,rfl⟩

/-- Every small slope change is realized at the original event on another
globally admissible embedded slice. There is no limiting step in this law. -/
theorem Marks.near_laws (r : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hh : h ≠ 0) (he : r.Exact) (ha : A ∈ EU F δ) (x : X) :
    ∀ᶠ L in 𝓝 (jet A x).2, LawAt F (D (A x)) (A x,L) := by
  have hd : Tendsto (fun L : J => (L,L)) (𝓝 (jet A x).2)
      (𝓝 ((jet A x).2,(jet A x).2)) := tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [hd.eventually (EU.approach H hper ha x)] with L hL
  obtain ⟨T,hT,_⟩ := hL
  have hk := r.lawAt (EU.data H hper) H hh he (hT 0).1 x
  have hE : T 0 x = A x := congrArg Prod.fst (hT 0).2.2
  rwa [hE,(hT 0).2.2] at hk

#print axioms Paired.near_commute
#print axioms Paired.near_readings
#print axioms Marks.near_laws
end ADM.Slice.Events
