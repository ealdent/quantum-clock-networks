import Formal.ClockInterveneSupply

/-! The stationary-explanation question for two separated deliveries.
Outside correlations are forbidden. Every connecting arm is subject to
a local phase switch. All systems have finite dimension. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Laws
variable {A B C D X Y : Type} (J : Laws A B C D)
variable (E : X → ℝ) (G : Y → ℝ)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [Fintype X] [Fintype Y]

/-- Account for all local effects and all angular scales simultaneously.
The second device sees both links and an independent fresh resource.
It may be redesigned, preserving the same law. -/
def Simulates (ρ : Table (A × B)) (τ : Table (C × D)) :=
  ∃ (F U : Type) (_ : Fintype F) (_ : Fintype U) (L : F → ℝ) (N : U → ℝ)
      (r : Table ((A × B) × X × Y)) (v : Table F)
      (W : Send ((X × Y) × F) (C × D) U),
    State r ∧ Invariant (J.handoff E G) r ∧ State v ∧
    Isometry W ∧ Conserves (sumLaw (sumLaw E G) L) J.meters N W ∧
    ∀ (t : ℝ) (a b : Bool) (P : Table (A × C)) (Q : Table (B × D)),
      Available J.firstSite P → Available J.secondSite Q →
      ∀ i j, weight (J.delayed E G r v W t a b) (reports P Q i j) =
        weight (J.showState ρ τ t a b) (reports P Q i j)

/-- If every visible entry has zero clock gap the competitor needs
nothing except independently dephased copies, the very same delivery
channel and the same idle link state as the actual source. -/
theorem baseline {ρ : Table (A × B)} {τ : Table (C × D)}
    (s : State ρ) (u : State τ) {μ : Table (X × Y)} (v : State μ)
    (p : Invariant (sumLaw E G) μ) (n : ¬ J.active ρ τ) :
    let r := tensor (cut J.clocks ρ) μ
    let z := cut J.meters τ
    State r ∧ Invariant (J.handoff E G) r ∧ State z ∧ Invariant J.meters z ∧
    Isometry (Pulse.pass (M := X × Y) (B := C × D)) ∧
    Conserves (sumLaw (sumLaw E G) J.meters) J.meters (sumLaw E G) Pulse.pass ∧
    ∀ (t : ℝ) (a b : Bool) (P : Table (A × C)) (Q : Table (B × D)),
      Invariant J.firstSite P → Invariant J.secondSite Q →
      weight (J.delayed E G r z Pulse.pass t a b) (tensor P Q) =
      weight (J.showState ρ τ t a b) (tensor P Q) := by
  intro r z
  refine ⟨tensor_state (cut_state _ s) v,tensor_fixed (fixed _ _) p,cut_state _ u,
    fixed _ _,Pulse.pass_iso,Pulse.pass_energy _ _,?_⟩
  intro t a b P Q h k
  rw [show r = tensor _ μ from rfl,J.direct _ _ v]
  exact J.fallback n t a b h k

/-- No appeal to the hypothetical machine's own energy law or its
normalization in this direction. A stationary handoff already fails. -/
theorem incompatible {ρ : Table (A × B)} {τ : Table (C × D)}
    (s : State ρ) (u : State τ) (w : J.active ρ τ) : ¬ J.Simulates E G ρ τ := by
  rintro ⟨F,U,_,_,L,N,r,v,W,_,p,_,_,_,fit⟩
  obtain ⟨t,P,Q,a,b,k⟩ := (J.criterion s u).mp w
  have g (i : Bool) : agree (J.delayed E G r v W t i i) P Q =
      agree (J.showState ρ τ t i i) P Q := by
    simp only [agree,Pulse.aligned,Pulse.split_weight,fit t i i P Q a b]
  have h (i : Bool) : J.delayed E G r v W t i i = later v W r := by
    rw [J.timing,J.both _ _ p]
  rw [← g false,← g true,h,h] at k
  exact lt_irrefl _ k

theorem classification [Nonempty X] [Nonempty Y]
    {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ) :
    J.Simulates E G ρ τ ↔ ¬ J.active ρ τ := by
  constructor
  · exact fun e w => J.incompatible E G s u w e
  intro n
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty (X × Y))
  have v : State (outer (fun y => diagOne y x)) := by
    apply outer_state
    simp [diagOne]
  obtain ⟨w,h,g,_,i,j,k⟩ := J.baseline E G s u
    (cut_state (sumLaw E G) v) (fixed _ _) n
  refine ⟨C × D,X × Y,inferInstance,inferInstance,J.meters,sumLaw E G,_,_,
    Pulse.pass,w,h,g,i,j,?_⟩
  intro t a b P Q e f l z
  exact k t a b _ _ (lawful e l) (lawful f z)

end Laws

end ClockNetwork.Intervene.Visibility
