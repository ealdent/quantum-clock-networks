import OscillatorADMDense

/-! # Positive compact profiles give uniform bands and uniform label convergence -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


variable {S : Set R}

theorem compact_image {X : Type} [TopologicalSpace X] {U : Set X} {F : X → R}
    (h : JointOn F U) (k : IsCompact U) : CompactSet (F '' U) := by
  letI : CompactSpace (↥U) := isCompact_iff_compactSpace.mp k
  let f : (↥U) → C(↥cell,ℝ) := fun x => view (F x.1)
  have c : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun x => ⟨x.1.property,mem_univ _⟩)
  have e : view '' (F '' U) = Set.range f := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨_,x.property,rfl⟩,rfl⟩
  rw [CompactSet,e]
  exact isCompact_range c

def values (S : Set R) : Set ℝ := {z | ∃ f ∈ S, ∃ y, z = eval y f}

theorem compact_values (h : CompactSet S) : IsCompact (values S) := by
  let ev : C(↥cell,ℝ) × (↥cell) → ℝ := fun p => p.1 p.2
  have e : values S = ev '' ((view '' S) ×ˢ (Set.univ : Set (↥cell))) := by
    ext z
    constructor
    · rintro ⟨f,hf,x,rfl⟩
      obtain ⟨y,hy,a⟩ := representative x
      exact ⟨(view f,⟨y,hy⟩),⟨mem_image_of_mem _ hf,mem_univ _⟩,a f⟩
    · rintro ⟨⟨g,x⟩,⟨⟨f,hf,e⟩,_⟩,rfl⟩
      change view f = g at e
      subst g
      exact ⟨f,hf,x.1,rfl⟩
  rw [e]
  exact (IsCompact.prod h isCompact_univ).image (continuous_fst.eval continuous_snd)

theorem CompactSet.bound (h : CompactSet S) : ∃ M : ℝ, 0 < M ∧
    ∀ f ∈ S, ∀ x, |eval x f| ≤ M := by
  obtain ⟨B,b⟩ := ((compact_values h).image continuous_abs).bddAbove
  exact ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun f hf x => (b (mem_image_of_mem _ ⟨f,hf,x,rfl⟩)).trans (le_max_left _ _)⟩

theorem CompactSet.band (h : CompactSet S) (hp : ∀ f ∈ S, Profile.Positive f) :
    ∃ K : Band, ∀ f ∈ S, ∀ x, eval x f ∈ K.interval := by
  by_cases hn : (values S).Nonempty
  · obtain ⟨a,ha,lo⟩ := (compact_values h).exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨b,hb,hi⟩ := (compact_values h).exists_isMaxOn hn continuous_id.continuousOn
    have p : 0 < a := by obtain ⟨f,hf,x,e⟩ := ha; rw [e]; exact hp f hf x
    exact ⟨⟨a,b,p,lo hb⟩,fun f hf x => ⟨lo ⟨f,hf,x,rfl⟩,hi ⟨f,hf,x,rfl⟩⟩⟩
  exact ⟨⟨1,1,one_pos,le_rfl⟩,fun f hf x => (hn ⟨_,f,hf,x,rfl⟩).elim⟩

theorem labels {X : Type} (h : CompactSet S) (f : X → R) (hf : ∀ x, f x ∈ S) :
    Labels (fun n x => (smoothMap n).map (f x)) f := by
  obtain ⟨M,hM,b⟩ := h.bound
  refine ⟨⟨M,hM,fun x => ?_⟩,?_⟩
  · exact b _ (hf x.1) x.2
  intro ε he
  filter_upwards [smooth_close h ε he] with n hn x
  exact hn _ (hf x.1) x.2

#print axioms compact_image
#print axioms CompactSet.bound
#print axioms CompactSet.band
#print axioms labels
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
