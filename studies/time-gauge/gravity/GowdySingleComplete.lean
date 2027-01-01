import GowdySinglePlateau

/-! # Fixed finite identification at all attainable compact calibrations -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
open Endpoints.Tomography (UniqueDiagonal)

theorem diagonal_merge {K : Set Point} (hu : UniqueDiagonal K) {z w : Point}
    (hz : z ∈ K) (hw : w ∈ K) (he : z = w ∨ z.1 = z.2 ∧ w.1 = w.2) : z = w := by
  rcases he with h|⟨h₁,h₂⟩
  · exact h
  obtain ⟨s,t⟩ := z
  obtain ⟨r,u⟩ := w
  change s = t at h₁
  change r = u at h₂
  subst t u
  exact congrArg (fun x => (x,x)) (hu _ _ hz hw)

def ResolvesPairs (S : Finset ℕ) (K : Set Point) : Prop :=
  ∀ z ∈ K, ∀ w ∈ K, (∀ i ∈ S, ∀ r ∈ axes, signal i r z ^ 2 = signal i r w ^ 2) → Blind z w

/-- One finite set suffices even for an entire rectangle of intervals,
provided that all equal-area pairs are identified with each other. -/
theorem fixed_sites {K : Set Point} (hK : IsCompact K) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ ResolvesPairs S K := by
  let E := fun j : ℕ => {p : Point × Point | Same 0 (areas p.1) (areas p.2) →
    Same j (areas p.1) (areas p.2) → p.1 = p.2 ∨ p.1.1 = p.1.2 ∧ p.2.1 = p.2.2}
  have cov : K ×ˢ K ⊆ ⋃ j, interior (E j) := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_cases e : z.1 = z.2 ∧ w.1 = w.2
    · obtain ⟨s,t⟩ := z
      obtain ⟨u,v⟩ := w
      obtain ⟨he,he'⟩ := e
      change s = t at he
      change u = v at he'
      subst t v
      refine mem_iUnion.mpr ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact (Near.all_boxes s u).mono (fun _ hh h₀ _ => hh h₀)
    by_cases eh : z = w
    · subst w
      have h : z.1 ≠ z.2 := fun h => e ⟨h,h⟩
      obtain ⟨j,hj⟩ := local_separate (areas_pos z) (fun e => h (Subtype.ext e))
      have hpair : Continuous (fun p : Point × Point => (areas p.1, areas p.2)) :=
        (areas_cont.comp continuous_fst).prodMk (areas_cont.comp continuous_snd)
      refine mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact ((hpair.tendsto (z,z)).eventually hj).mono fun _ h h₀ h' => Or.inl (areas_inj (h h₀ h'))
    · have hp : ∃ j, ¬Same j (areas z) (areas w) := by
        by_contra! ha
        exact e ((global_separate ha).resolve_left eh)
      obtain ⟨j,hj⟩ := hp
      unfold Same at hj
      push Not at hj
      obtain ⟨r,hr,hr'⟩ := hj
      let A := fun p : Point × Point => signal j r p.1 ^ 2 - signal j r p.2 ^ 2
      have hc : Continuous A :=
        (((signal_cont j r).comp continuous_fst).pow 2).sub
          (((signal_cont j r).comp continuous_snd).pow 2)
      have ha : A (z,w) ≠ 0 := by
        simpa only [A,signal,sub_ne_zero,trans_areas] using hr'
      refine mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact (hc.continuousAt.eventually_ne ha).mono (fun p h _ h' =>
        (h (sub_eq_zero.mpr (by simpa only [signal,trans_areas] using h' r hr))).elim)
  obtain ⟨B,hB⟩ := (hK.prod hK).elim_finite_subcover _ (fun _ => isOpen_interior) cov
  refine ⟨insert 0 B,by simp,?_⟩
  intro z hz w hw he
  have hs : ∀ j ∈ insert 0 B, Same j (areas z) (areas w) := by
    intro j hj r hr
    simpa only [signal,trans_areas] using he j hj r hr
  obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp (hB (show (z,w) ∈ K ×ˢ K from ⟨hz,hw⟩))
  exact (show (z,w) ∈ E j from interior_subset hh) (hs 0 (by simp))
    (hs j (Finset.mem_insert_of_mem hj))


theorem fixed_sites_unique {K : Set Point} (hK : IsCompact K) (ho : UniqueDiagonal K) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ Separates S K := by
  obtain ⟨S,hS,h⟩ := fixed_sites hK
  exact ⟨S,hS,fun z hz w hw e => diagonal_merge ho hz hw (h z hz w hw e)⟩

#print axioms fixed_sites
#print axioms fixed_sites_unique

theorem finite_separate {K : Set Point} (hK : IsCompact K) (ho : ∀ z ∈ K, z.1 ≠ z.2) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ Separates S K :=
  fixed_sites_unique hK (Endpoints.Tomography.off_diagonal ho)

end ADM.Gowdy.Single
