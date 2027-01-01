import SliceEventsLimitNear

/-! # Weak event continuity and closure force sharp local metric readings -/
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

/-- An operator law is needed only on small slopes at the very same event. -/
theorem signed_tests {d : Readout Ω E} (H : SmoothFamily F) (hz : z ∈ Multi.common F)
    (ξ₀ : Ω) {S : Set C(Ω,ℝ)}
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (d.avg f) (d.avg g))
    (hS : ∀ᶠ L in 𝓝 z.2, ∀ μ : V →L[ℝ] ℝ, N F μ (z.1,L) ∈ S)
    (hl : ∀ᶠ L in 𝓝 z.2, LawAt F d (z.1,L)) :
    Signed.Tests d H hz ξ₀ := by
  intro i j hij
  refine ⟨S,hc,?_⟩
  let a := Signed.axes i j
  have hi := Signed.axes_inj hij.ne
  have ht := (continuous_snd.tendsto z).comp (Signed.slant_tendsto z ((F ξ₀).n z) a)
  filter_upwards [ht.eventually hS,ht.eventually hl,
    Signed.graph_rows H hz ξ₀ a hi] with t hs h g
  refine ⟨?_,?_⟩
  · rw [g.reading]
    exact hs _
  · intro v w Y W hY hW
    rw [← g.mul hY hW]
    exact h _ _ _ _ _ (g.mixed hz hY) (g.right hz hY)

/-- Sharpness at the chosen jet only requires weak continuity of the
normal readings at this event. There is no uniformity assumption across
events, slopes, covectors or test vectors. -/
theorem Marks.sharp_at (r : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (ξ₀ : Ω) (hh : h ≠ 0) (p : Paired (EU F δ) F D h)
    (he : r.Exact) (ha : A ∈ EU F δ) (x : X) (hw : SlopeWeak F D (jet A x)) :
    SharpAt (D (A x)) F (jet A x) := by
  have hz := (EU.data H hper).common A ha x
  obtain ⟨S,hc,hS⟩ := p.near_readings H hper hh ha x hw
  exact Signed.sharp_of_tests H hz ξ₀
    (signed_tests H hz ξ₀ hc hS (r.near_laws H hper hh he ha x))

/-- The reverse implication uses only sharpness of the outer normal row.
It does not require a regularity assumption on the measuring map. -/
theorem SharpAt.mark_law {d : Readout Ω E} (hs : SharpAt d F z)
    (hz : z ∈ Multi.common F) : LawAt F d z := by
  intro l μ X Y W hm hw
  have he : W = X*Y := by
    ext ξ
    rw [← hw,ContinuousMap.mul_apply,← hm,Sample.Binary.mixed_normal (hz ξ)]
    change _ = μ (z.2 (Cone.timeForm (F ξ) z ((F ξ).n z) • _))
    rw [Cone.timeForm_normal (hz ξ),one_smul]
  rw [he]
  by_cases hy : ∀ ξ, Y ξ = 0
  · rw [show Y = 0 from ContinuousMap.ext hy]
    simp
  obtain ⟨u,hu⟩ := not_forall.mp hy
  apply Eq.symm
  apply d.mem_sharp.mp
  apply hs
  intro ξ η h
  apply mul_right_cancel₀ hu
  rw [← hm,← hm,(Prod.mk.inj h).2]

theorem Marks.exact_iff_sharp (r : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (ξ₀ : Ω) (hh : h ≠ 0) (p : Paired (EU F δ) F D h)
    (hw : ∀ A ∈ EU F δ, ∀ x, SlopeWeak F D (jet A x)) :
    r.Exact ↔ ∀ A ∈ EU F δ, ∀ x, SharpAt (D (A x)) F (jet A x) := by
  refine ⟨fun he A ha x => r.sharp_at H hper ξ₀ hh p he ha x (hw A ha x),?_⟩
  intro hs
  exact (r.exact_iff (EU.data H hper) H hh).2 fun A ha x =>
    (hs A ha x).mark_law ((EU.data H hper).common A ha x)

#print axioms signed_tests
#print axioms Marks.sharp_at
#print axioms SharpAt.mark_law
#print axioms Marks.exact_iff_sharp

end ADM.Slice.Events
