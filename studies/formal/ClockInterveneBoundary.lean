import Formal.ClockInterveneModesTest

/-! Arbitrary finite links. Each local bit controls one clock and
one entire accessible arm. Equal settings fix every stationary
handoff. This part allows an unrestricted common downstream function. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Laws
variable {A B C D X Y Z : Type} (J : Laws A B C D)
variable (E : X → ℝ) (G : Y → ℝ)

def handoff := sumLaw J.clocks (sumLaw E G)

def switch (t : ℝ) (a b : Bool) (x : (A × B) × X × Y) :=
  gates J.h J.k t a b x.1 * gates E G t a b x.2

theorem factor (t : ℝ) (a b : Bool) (x : (A × B) × X × Y) :
    J.switch E G t a b x =
    adjust t a (J.h x.1.1 + E x.2.1) * adjust t b (J.k x.1.2 + G x.2.2) := by
  cases a <;> cases b <;> simp [switch,gates,adjust,mul_add,Pulse.wave_add]
  ring

theorem switch_unit (t : ℝ) (a b : Bool) (x : (A × B) × X × Y) :
    J.switch E G t a b x * conj (J.switch E G t a b x) = 1 := by
  rw [J.factor,map_mul,mul_mul_mul_comm,adjust_unit,adjust_unit,one_mul]

/-- Use the same private settings in the two local interactions.
No off-apparatus path from a setting to the response is permitted. -/
def send (r : Table ((A × B) × X × Y)) (t : ℝ) (a b : Bool) :=
  Pulse.kick (J.switch E G t a b) r

theorem both {r : Table ((A × B) × X × Y)} (s : Invariant (J.handoff E G) r)
    (t : ℝ) (a : Bool) : J.send E G r t a a = r := by
  cases a
  · funext i j
    simp [send,Pulse.kick,switch,gates,adjust]
  have eq : J.switch E G t true true = Pulse.wave ∘ (fun x => t * J.handoff E G x) := by
    funext x
    simp only [switch,joined,Function.comp_apply,handoff,clocks,sumLaw,mul_add,Pulse.wave_add]
  rw [send,eq]
  exact Pulse.fixed_state (fun i j e => s i j (fun h => e (by rw [h])))

theorem repeated {r : Table ((A × B) × X × Y)} (s : Invariant (J.handoff E G) r)
    (t : ℝ) (a : Bool) (f : Table ((A × B) × X × Y) → Z) :
    f (J.send E G r t a a) = f r := by rw [J.both E G s]

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- One fixed comparison pair excludes all stationary preparations.
Even the numerical error bound is uniform over the spectra and sizes
of the links, the stationary state, and the downstream response. -/
theorem uniform_margin {ρ : Table (A × B)} {τ : Table (C × D)}
    (s : State ρ) (u : State τ) {x y : Lab A B C D} (w : J.transition ρ τ x y) :
    let t := J.scaleFor x y
    let δ := ‖ρ (order x).1 (order y).1‖ * ‖τ (order x).2 (order y).2‖
    ∃ P Q, Available J.firstSite P ∧ Available J.secondSite Q ∧ 0 < δ ∧
      ∀ {X Y : Type} (E : X → ℝ) (G : Y → ℝ) (r : Table ((A × B) × X × Y)),
      Invariant (J.handoff E G) r →
      ∀ (f : Table ((A × B) × X × Y) → ℝ) (ε : ℝ),
      (∀ i : Bool, |agree (J.showState ρ τ t i i) P Q - f (J.send E G r t i i)| ≤ ε) →
      δ ≤ ε := by
  intro t δ
  obtain ⟨P,Q,a,b,g,k⟩ := J.witnessed s u w
  rw [mul_assoc] at g k
  refine ⟨P,Q,a,b,?_,?_⟩
  · exact pos_of_mul_pos_right g (by norm_num)
  intro X Y E G r p f ε z
  have l := z false
  have h := z true
  rw [J.both _ _ p] at l h
  dsimp [δ,t] at *
  linarith [(abs_le.mp l).2,(abs_le.mp h).1]
end Laws

end ClockNetwork.Intervene.Visibility
