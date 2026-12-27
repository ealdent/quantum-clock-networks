import Formal.ClockInterveneCarriedSignal

/-! A complete criterion from *separate* measurements. The same
spectrum criterion suffices to fool every invariant joint effect. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {I M : Type}

inductive Local : Table (Duo I) → Prop
  | count (i : Duo I) : Local (blade i i)
  | phase (q : Query I) (s : Bool) : Local (ask q s)

theorem local_law [Fintype I] (h : I → ℝ) {F : Table (Duo I)} (a : Local F) :
    Positive F ∧ Invariant (inside h) F := by
  cases a with
  | count i => exact (populations (inside h)).1 i
  | phase q s => exact ⟨ask_pos q s,ask_fixed h q s⟩

variable [Fintype I]

/-- Agreement on all joint answer probabilities for independently
selected questions. Comparing moments requires no fitted detector. -/
def Same (ρ σ : Table (Four I)) :=
  ∀ F G, Local F → Local G → weight ρ (localPair F G) = weight σ (localPair F G)

theorem stable_same (h : I → ℝ) (ρ : Table (Four I)) :
    Same (cut (law h) ρ) ρ := by
  intro _ _ a b
  exact invariant_read (paired_fixed (local_law h a).2 (local_law h b).2) _

theorem moments {ρ σ : Table (Four I)} (s : State ρ) (n : State σ) (a : Same ρ σ) :
    mass screen ρ = mass screen σ ∧ bright screen ρ = bright screen σ := by
  have e (i : I) :=
    a _ _ (Local.count (twin i)) (Local.count (twin i))
  have t (q : Query I) : contrast ρ q = contrast σ q := by
    simp only [contrast,answers,a _ _ (Local.phase q _) (Local.phase q _)]
  constructor
  · rw [← population_mass,← population_mass]
    simp only [e]
  rw [← reconstructed s,← reconstructed n]
  simp only [recovered,t,e]

variable [Fintype M] {h : I → ℝ} {E : M → ℝ}
theorem against_any_channel {D : Type} [Fintype D] [Nonempty I]
    {ρ : Table (Duo I × M)} (s : State ρ) (p : Invariant (sumLaw (first h) E) ρ)
    {V : Send M (Duo I) D} (a : State (emit ρ V))
    (e : Same (emit ρ V) (freshSource I)) : Fits (required h) E := by
  have k := moments a fresh_valid.1 e
  exact detects_all s p _ k.1 k.2

/-- Exact spectrum threshold for an imitation. Only the matching
construction needs a conserving channel. -/
theorem capacity_iff [Nonempty I] (e : Function.Injective h) :
    (∃ σ, Possible h E σ ∧ Same σ (freshSource I)) ↔ Fits (required h) E := by
  constructor
  · rintro ⟨σ,a,b⟩
    have k := moments (stationary_output a).1 fresh_valid.1 b
    exact (possible_iff e).mp ⟨_,a,k⟩
  intro a
  exact ⟨_,realizes e a,stable_same _ _⟩

theorem dimension_floor [Nonempty I] (e : Function.Injective h)
    {σ : Table (Four I)} (a : Possible h E σ) (q : Same σ (freshSource I)) :
    Fintype.card I ≤ Fintype.card M :=
  size_needed (required_inj e) ((capacity_iff e).mp ⟨_,a,q⟩)

theorem dimension_attained [Nonempty I] (e : Function.Injective h) :
    ∃ σ, Possible h (fun i => -required h i) σ ∧
      ∀ F, Invariant (law h) F → weight σ F = weight (freshSource I) F :=
  ⟨_,canonical e,fun _ s => invariant_read s _⟩

end ClockNetwork.Intervene.Carrier
