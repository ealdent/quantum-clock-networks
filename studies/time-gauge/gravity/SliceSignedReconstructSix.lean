import SliceSignedReconstructBase

/-! # Reconstruction of the joint metric and marked normal from six signed bands -/
noncomputable section
namespace ADM.Slice.Signed
open Cone ContinuousMeter
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

section
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)

/-- Agreement at the event and on its oriented normal entails agreement
of the three scalar coordinates in every direction. -/
theorem geometry_same {ξ η : Ω} {l : Cov} (hl : l ≠ 0)
    (he : ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z)) :
    let p := geometry H hz ξ₀ hl
    p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η := by
  obtain ⟨hg,hn⟩ := Prod.mk.inj he
  have hu := Endpoint.up_of_metric (hz ξ) (hz η) hg
  simp only [geometry_r,geometry_a,geometry_b,hn,hu,and_self]

/-- The rate and the two characteristic endpoints recover the spatial
shift and directional inverse-metric entry at this jet. -/
theorem geometry_data {ξ η : Ω} {l : Cov} (hl : l ≠ 0)
    (he : let p := geometry H hz ξ₀ hl
          p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η) :
    timeForm (F ξ₀) z ((F ξ).n z) = timeForm (F ξ₀) z ((F η).n z) ∧
    l (pull (F ξ₀) z ((F ξ).n z)) = l (pull (F ξ₀) z ((F η).n z)) ∧
    l ((F ξ).up z l) = l ((F η).up z l) := by
  simp only [geometry_r,geometry_a,geometry_b] at he
  obtain ⟨h₀,h₁,h₂⟩ := he
  rw [← h₀] at h₁ h₂
  exact ⟨h₀,recover_speeds (timeForm_ne (hz ξ₀) (hz ξ)) (directional_pos (hz ξ) hl)
    (directional_pos (hz η) hl) h₁ h₂⟩

/-- Only the upper triangle is needed. Its diagonal gives the three
coordinates of each normal's spatial projection. -/
theorem geometry_six_iff {ξ η : Ω} :
    (∀ i j : Fin 3, i ≤ j →
      let p := geometry H hz ξ₀ (ray_ne i j)
      p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η) ↔
    ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) := by
  refine ⟨fun h => ?_,fun he i j _ => geometry_same H hz ξ₀ (ray_ne i j) he⟩
  have hd (i j : Fin 3) (hij : i ≤ j) :=
    geometry_data H hz ξ₀ (ray_ne i j) (h i j hij)
  have he₀ := (hd 0 0 le_rfl).1
  have hx : pull (F ξ₀) z ((F ξ).n z) = pull (F ξ₀) z ((F η).n z) := by
    funext i
    have hi := (hd i i le_rfl).2.1
    simp only [ray,axisCov,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply] at hi
    linarith only [hi]
  have hn : (F ξ).n z = (F η).n z := by
    calc
      _ = _ := (Cone.split (hz ξ₀) ((F ξ).n z)).symm
      _ = _ := by rw [he₀,hx]; exact Cone.split (hz ξ₀) ((F η).n z)
  exact Prod.ext (recover_six (hz ξ) (hz η) hn fun i j hij => (hd i j hij).2.2) hn

end

variable [CompactSpace Ω] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)

/-- The reference rate and both endpoints are sharp on the six fixed
directions. There is no requirement that the normals coincide. -/
def SixBands : Prop :=
  ∀ i j : Fin 3, i ≤ j →
    let p := geometry H hz ξ₀ (ray_ne i j)
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp

/-- Labels indistinguishable by sharp readings have exactly the same marked
metric and normal whenever the six bands are sharp. -/
theorem same_of_sixBands (h : SixBands D H hz ξ₀) {ξ η : Ω}
    (he : ∀ f : C(Ω,ℝ), f ∈ D.sharp → f ξ = f η) :
    ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) := by
  apply (geometry_six_iff H hz ξ₀).mp
  intro i j hij
  obtain ⟨hr',ha,hb⟩ := h i j hij
  exact ⟨he _ hr',he _ ha,he _ hb⟩

/-- An exact characterization on the quotient by equality of the marked
event data. The readout may still distinguish additional labels. -/
theorem sixBands_iff :
    SixBands D H hz ξ₀ ↔
      ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) →
        f ξ = f η) → f ∈ D.sharp := by
  constructor
  · intro h f hf
    exact D.sharp_iff_indistinguishable.mpr
      fun ξ η he => hf ξ η (same_of_sixBands D H hz ξ₀ h he)
  · intro h i j _
    exact ⟨h _ fun _ _ he => (geometry_same H hz ξ₀ (ray_ne i j) he).1,
      h _ fun _ _ he => (geometry_same H hz ξ₀ (ray_ne i j) he).2.1,
      h _ fun _ _ he => (geometry_same H hz ξ₀ (ray_ne i j) he).2.2⟩

theorem sharp_all_directions (h : SixBands D H hz ξ₀) {l : Cov} (hl : l ≠ 0) :
    let p := geometry H hz ξ₀ hl
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  have hs := (sixBands_iff D H hz ξ₀).mp h
  exact ⟨hs _ fun _ _ he => (geometry_same H hz ξ₀ hl he).1,
    hs _ fun _ _ he => (geometry_same H hz ξ₀ hl he).2.1,
    hs _ fun _ _ he => (geometry_same H hz ξ₀ hl he).2.2⟩

theorem sharp_eq_top_of_sixBands (h : SixBands D H hz ξ₀)
    (hinj : Function.Injective (fun ξ => ((F ξ).g z.1,(F ξ).n z))) : D.sharp = ⊤ := by
  apply top_unique
  intro f _
  exact (sixBands_iff D H hz ξ₀).mp h f fun _ _ he => congrArg f (hinj he)

/-- The reference label is arbitrary, including when its marked normal
has the opposite sign to the old reference. -/
theorem sixBands_reference (η₀ : Ω) :
    SixBands D H hz ξ₀ ↔ SixBands D H hz η₀ := by
  rw [sixBands_iff,sixBands_iff]

/-- A joint family of jets resolves every continuous reading determined by
the ambient metric and marked normal at those jets. -/
theorem sixBands_iff_family {ι : Type*} {w : ι → Jet}
    (hw : ∀ i, w i ∈ Multi.common F) (ω₀ : ι → Ω) :
    (∀ i, SixBands D H (hw i) (ω₀ i)) ↔
    ∀ f : C(Ω,ℝ), (∀ ξ η, (∀ i, ((F ξ).g (w i).1,(F ξ).n (w i)) =
      ((F η).g (w i).1,(F η).n (w i))) → f ξ = f η) → f ∈ D.sharp := by
  constructor
  · intro h f hf
    apply D.sharp_iff_indistinguishable.mpr
    intro ξ η he
    exact hf ξ η fun i => same_of_sixBands D H (hw i) (ω₀ i) (h i) he
  · intro h i
    apply (sixBands_iff D H (hw i) (ω₀ i)).mpr
    intro f hf
    exact h f fun ξ η he => hf ξ η (he i)

/-- Pairs of labels can be separated at different events. -/
theorem sharp_eq_top_of_band_events
    (h : ∀ ξ η : Ω, ξ ≠ η → ∃ z : Jet, ∃ hz : z ∈ Multi.common F, ∃ ξ₀ : Ω,
      SixBands D H hz ξ₀ ∧ ((F ξ).g z.1,(F ξ).n z) ≠ ((F η).g z.1,(F η).n z)) :
    D.sharp = ⊤ := by
  apply top_unique
  intro f _
  apply D.sharp_iff_indistinguishable.mpr
  intro ξ η he
  by_cases heq : ξ = η
  · exact congrArg f heq
  obtain ⟨_,hz,ξ₀,hbands,hne⟩ := h ξ η heq
  exact False.elim (hne (same_of_sixBands D H hz ξ₀ hbands he))

#print axioms geometry_same
#print axioms geometry_data
#print axioms geometry_six_iff
#print axioms same_of_sixBands
#print axioms sixBands_iff
#print axioms sharp_all_directions
#print axioms sharp_eq_top_of_sixBands
#print axioms sixBands_reference
#print axioms sixBands_iff_family
#print axioms sharp_eq_top_of_band_events

end ADM.Slice.Signed
