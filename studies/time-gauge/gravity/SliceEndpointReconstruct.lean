import SliceEndpointReconstructBase

/-! # Sharp readings determined by the geometry at one or several events -/
noncomputable section
namespace ADM.Slice.Endpoint
open Cone ContinuousMeter
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

variable [CompactSpace Ω] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z))

/-- The reference rate and both endpoints are sharp on the six fixed
directions. There is no requirement that the normals coincide. -/
def SixBands : Prop :=
  ∀ i j : Fin 3, i ≤ j →
    let p := geometry H hz ξ₀ hr (ray_ne i j)
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp

/-- Labels indistinguishable by sharp readings have exactly the same marked
metric and normal whenever the six bands are sharp. -/
theorem same_of_sixBands (h : SixBands D H hz ξ₀ hr) {ξ η : Ω}
    (he : ∀ f : C(Ω,ℝ), f ∈ D.sharp → f ξ = f η) :
    ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) := by
  apply (geometry_six_iff H hz ξ₀ hr).mp
  intro i j hij
  obtain ⟨hr',ha,hb⟩ := h i j hij
  exact ⟨he _ hr',he _ ha,he _ hb⟩

/-- An exact characterization on the quotient by equality of the marked
event data. The readout may still distinguish additional labels. -/
theorem sixBands_iff :
    SixBands D H hz ξ₀ hr ↔
      ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) →
        f ξ = f η) → f ∈ D.sharp := by
  constructor
  · intro h f hf
    exact D.sharp_iff_indistinguishable.mpr
      fun ξ η he => hf ξ η (same_of_sixBands D H hz ξ₀ hr h he)
  · intro h i j _
    exact ⟨h _ fun _ _ he => (geometry_same H hz ξ₀ hr (ray_ne i j) he).1,
      h _ fun _ _ he => (geometry_same H hz ξ₀ hr (ray_ne i j) he).2.1,
      h _ fun _ _ he => (geometry_same H hz ξ₀ hr (ray_ne i j) he).2.2⟩

/-- Within this orientation class, even the normal at the fixed jet
is determined by its ambient metric. -/
theorem sixBands_iff_metric :
    SixBands D H hz ξ₀ hr ↔
      ∀ f : C(Ω,ℝ), (∀ ξ η, (F ξ).g z.1 = (F η).g z.1 → f ξ = f η) → f ∈ D.sharp := by
  rw [sixBands_iff]
  constructor
  · intro h f hf
    exact h f fun ξ η he => hf ξ η (Prod.mk.inj he).1
  · intro h f hf
    exact h f fun ξ η he => hf ξ η (Prod.ext he
      (normal_of_metric (hz ξ) (hz η) he (hr ξ) (hr η)))

theorem sharp_all_directions (h : SixBands D H hz ξ₀ hr) {l : Cov} (hl : l ≠ 0) :
    let p := geometry H hz ξ₀ hr hl
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  have hs := (sixBands_iff D H hz ξ₀ hr).mp h
  exact ⟨hs _ fun _ _ he => (geometry_same H hz ξ₀ hr hl he).1,
    hs _ fun _ _ he => (geometry_same H hz ξ₀ hr hl he).2.1,
    hs _ fun _ _ he => (geometry_same H hz ξ₀ hr hl he).2.2⟩

theorem sharp_eq_top_of_sixBands (h : SixBands D H hz ξ₀ hr)
    (hinj : Function.Injective (fun ξ => ((F ξ).g z.1,(F ξ).n z))) : D.sharp = ⊤ := by
  apply top_unique
  intro f _
  exact (sixBands_iff D H hz ξ₀ hr).mp h f fun _ _ he => congrArg f (hinj he)

/-- Once a jet resolves all continuous functions of the ambient metric,
the same holds for any admissible jet and oriented reference at that event. -/
theorem sixBands_change_jet (h : SixBands D H hz ξ₀ hr) {w : Jet}
    (hw : w ∈ Multi.common F) (η₀ : Ω)
    (hr' : ∀ η, 0 < timeForm (F η₀) w ((F η).n w)) (he : z.1 = w.1) :
    SixBands D H hw η₀ hr' := by
  rw [sixBands_iff_metric] at h ⊢
  rwa [he] at h

/-- The label can record a whole collection of events. A continuous reading
depending only on the joint data is sharp, even if no individual event
determines it and even if different labels agree on all the selected jets. -/
theorem sixBands_iff_family {ι : Type*} {w : ι → Jet}
    (hw : ∀ i, w i ∈ Multi.common F) (ω₀ : ι → Ω)
    (hpos : ∀ i ξ, 0 < timeForm (F (ω₀ i)) (w i) ((F ξ).n (w i))) :
    (∀ i, SixBands D H (hw i) (ω₀ i) (hpos i)) ↔
    ∀ f : C(Ω,ℝ), (∀ ξ η, (∀ i, (F ξ).g (w i).1 = (F η).g (w i).1) →
      f ξ = f η) → f ∈ D.sharp := by
  constructor
  · intro h f hf
    apply D.sharp_iff_indistinguishable.mpr
    intro ξ η he
    exact hf ξ η fun i =>
      (Prod.mk.inj (same_of_sixBands D H (hw i) (ω₀ i) (hpos i) (h i) he)).1
  · intro h i
    apply (sixBands_iff_metric D H (hw i) (ω₀ i) (hpos i)).mpr
    intro f hf
    exact h f fun ξ η he => hf ξ η (he i)

/-- Each pair may be separated at its own event, with its own jet and
reference frame, on a common family of labels. -/
theorem sharp_eq_top_of_band_events
    (h : ∀ ξ η : Ω, ξ ≠ η → ∃ z : Jet, ∃ hz : z ∈ Multi.common F, ∃ ξ₀ : Ω,
      ∃ hr : ∀ ω, 0 < timeForm (F ξ₀) z ((F ω).n z),
        SixBands D H hz ξ₀ hr ∧
        ((F ξ).g z.1,(F ξ).n z) ≠ ((F η).g z.1,(F η).n z)) : D.sharp = ⊤ := by
  apply top_unique
  intro f _
  apply D.sharp_iff_indistinguishable.mpr
  intro ξ η he
  by_cases heq : ξ = η
  · exact congrArg f heq
  obtain ⟨_,hz,ξ₀,hr,hbands,hne⟩ := h ξ η heq
  exact False.elim (hne (same_of_sixBands D H hz ξ₀ hr hbands he))

#print axioms same_of_sixBands
#print axioms sixBands_iff
#print axioms sixBands_iff_metric
#print axioms sharp_all_directions
#print axioms sharp_eq_top_of_sixBands
#print axioms sixBands_change_jet
#print axioms sixBands_iff_family
#print axioms sharp_eq_top_of_band_events

end ADM.Slice.Endpoint
