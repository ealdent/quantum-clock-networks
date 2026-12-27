import ClockFlow.StaticBounds

/-! If every small subcollection has a possibly different candidate state, the entire menu has one common candidate. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}

omit [T2Space D] [FiniteDimensional ℝ D] in
theorem collect [Nonempty T] {c : E →L[ℝ] D} (inj : Set.InjOn c W)
    (x : D) (h : x ∈ ⋂ t, c '' band W F p δ t) : fits W F p δ Set.univ := by
  have all := Set.mem_iInter.mp h
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨w,b,rfl⟩ := all t
  refine ⟨w,b.1,?_⟩
  intro u _
  obtain ⟨y,d,e⟩ := all u
  rw [← inj d.1 b.1 e]
  exact d.2

theorem global (m : Model W) (c : E →L[ℝ] D) (inj : Set.InjOn c W) :
    fits W F p δ Set.univ ↔
    ∀ s : Finset T, s.card≤finrank ℝ D + 1 → fits W F p δ (s : Set T) := by
  refine ⟨fun h _ _ => restrict h (Set.subset_univ _),?_⟩
  intro h
  cases isEmpty_or_nonempty T with
  | inl hT =>
    obtain ⟨x,w⟩ := m.populated
    exact ⟨x,w,fun t => isEmptyElim t⟩
  | inr hT =>
    have v : (⋂ t, c '' band W F p δ t).Nonempty := by
      apply Convex.helly_theorem_compact' (𝕜:=ℝ)
      · exact fun t => (shape m F p δ t).linear_image c.toLinearMap
      · exact fun t => (bounded m F p δ t).image c.continuous
      intro s b
      obtain ⟨x,w,g⟩ := h s b
      refine ⟨c x,Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun a => ?_⟩
      exact ⟨x,⟨w,g t a⟩,rfl⟩
    obtain ⟨x,k⟩ := v
    exact collect inj x k

theorem finite [T2Space E] [FiniteDimensional ℝ E] (m : Model W) :
    fits W F p δ Set.univ ↔
    ∀ s : Finset T, s.card≤finrank ℝ E + 1 → fits W F p δ (s : Set T) :=
  global m (ContinuousLinearMap.id ℝ E) (fun _ _ _ _ h => h)

end ClockFlow.StaticTest
