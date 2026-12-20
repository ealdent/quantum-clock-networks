import Formal.ClockCyclicReadGuarantee

/-!
The supremum over all finite inputs of prescribed purity and all independent reader lotteries. The upper class allows arbitrary effects. Sharpness already holds on stationary pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


def guarantees (P : ℝ) : Set ℝ :=
  {x | ∃ (Z I : Type) (_ : Fintype Z) (_ : Fintype I)
      (F : Z → ℝ) (ρ : Mat Z) (T : I → Operator (Z × Z)) (w t s : I → ℝ),
    State ρ ∧ purity ρ = P ∧ (∀ i, Effect (T i)) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ v, UnitPhases v →
      x ≤ (ExchangeRead.chance w T F (rotate v ρ) t s true +
        ExchangeRead.chance w T F (rotate v ρ) t s false)/2}

theorem strict {x : ℝ} (h : x ∈ guarantees P) : x < ceiling P := by
  obtain ⟨Z,I,_,_,F,σ,T,w,t,s,a,rfl,b,c,k,u⟩ := h
  obtain ⟨v,j,y,_⟩ := ExchangeLimit.absolute a c k F t s b
  exact (u v j).trans_lt y

theorem included {x : ℝ} (h : State ρ) (a : purity ρ = P) (r : Robust F H ρ s x) :
    x ∈ guarantees P := by
  obtain ⟨T,b,_,u⟩ := r
  refine ⟨Z,Unit,inferInstance,inferInstance,F,ρ,fun _ => T,fun _ => 1,fun _ => 0,fun _ => s,
    h,a,fun _ => b,fun _ => zero_le_one,by simp,fun v e => ?_⟩
  simp [ExchangeRead.chance,u v e]

open Filter Topology

theorem supremum (a : 0 < P) (b : P ≤ 1) :
    IsLUB (guarantees P) (ceiling P) ∧ ceiling P ∉ guarantees P := by
  refine ⟨⟨fun _ h => (strict h).le,?_⟩,fun h => (strict h).false⟩
  obtain ⟨r,p,w,g,_,e⟩ := choose a b
  intro x h
  apply le_of_tendsto (limit P)
  filter_upwards [eventually_ge_atTop 1] with m y
  have q : 0 < m := y
  have t : r ≤ r*m := Nat.le_mul_of_pos_right _ q
  have z := state (p.trans_le t) t g
  have k := purity_source (p.trans_le t) t w
  have v := robust p q rfl g
  rw [e] at v
  exact h (included z (k.trans e) v)

end ClockNetwork.CyclicRead
