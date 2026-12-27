import Formal.ClockWalkReturnsTable

/-!
The number of zero modes is two minus the number of distinct nonempty fundamental words, truncated at zero. Only one closed walk per oriented link is tested.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkReturns
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open FreeClock
variable {z₀ : Qubit}

variable {W : V → List E}
variable [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem routes (c : Connected G r) :
    ∃ W : V → List E, (∀ x, Walk G r x (W x)) ∧ W r = [] := by
  choose W w using c
  refine ⟨fun x => if x = r then [] else W x,fun x => ?_,if_pos rfl⟩
  dsimp only
  by_cases j : x = r
  · subst x
    rw [if_pos rfl]
    exact .start
  rw [if_neg j]
  exact w x

theorem empty (p : Probe M n) (s : Undirected G) (w : ∀ x, Walk G r x (W x))
    (e : W r = []) : (defects G W).card = 0 ↔ Consistent G r := by
  have c : Connected G r := fun x => ⟨_,w x⟩
  rw [card_eq_zero,no_defects p,fundamental p s w e]
  refine ⟨fun a => (WalkClock.fixed p c).mp (solution p s c a),fun h _ a => ?_⟩
  exact (empty_iff p).mpr (h a .start)

theorem one_or_less (p : Probe M n) (s : Undirected G) (w : ∀ x, Walk G r x (W x))
    (e : W r = []) : (defects G W).card ≤ 1 ↔ EvenClosed G r := by
  refine ⟨fun h => ?_,at_most_one p s w⟩
  obtain ⟨z,j,a⟩ := nontrivial p s h
  exact even_necessary p j ((fundamental p s w e).mp a)

theorem count (p : Probe M n) (s : Undirected G) (w : ∀ x, Walk G r x (W x))
    (e : W r = []) : FreeClock.size G M = 2 - (defects G W).card := by
  have c : Connected G r := fun x => ⟨_,w x⟩
  have a : FreeClock.size G M ≤ 2 := FreeClock.bound c
  have b := (FreeClock.complete p c).trans (empty p s w e).symm
  have d := (zero_modes p s c).trans (not_congr (one_or_less p s w e).symm)
  omega

theorem finite_test (E : Type) [Fintype E] :
    ∃ (M : E → Mat Bit) (n : ℕ), Probe M n ∧
      ∀ (V : Type) (_ : Fintype V) (G : V → E → V → Prop) (r : V),
        Undirected G → Connected G r →
          (FreeClock.size G M = 2 ↔ Free G r) ∧
          (FreeClock.size G M = 1 ↔ EvenClosed G r ∧ OddReturn G r) ∧
          (FreeClock.size G M = 0 ↔ ¬ EvenClosed G r) ∧
          (∀ W : V → List E, (∀ x, Walk G r x (W x)) → W r = [] →
             FreeClock.size G M = 2 - (defects G W).card) := by
  obtain ⟨M,_,p⟩ := WalkProbe.available (E:=E) (k:=Fintype.card E) Nat.lt_two_pow_self.le
  exact ⟨M,_,p,fun _ _ _ _ s c => ⟨detects p c,single p s c,zero_modes p s c,
    fun _ w e => count p s w e⟩⟩

end ClockNetwork.WalkReturns
