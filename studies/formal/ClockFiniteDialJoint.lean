import Formal.ClockFiniteDialProduct

/-!
Stationary simulation for a complete measurement, with one and the
same collection of commuting-with-energy effects for all outcomes.
No measurement on a nonstationary input is assumed available.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y A L : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype A] [Fintype L]

open Stationary Reservoir

theorem conserved_measurement {H : Operator X} (s : SymmetricOp H)
    {M : L → Operator X} (h : POVM M) :
    ∃! T : L → Operator X, POVM T ∧ ∀ i, Commute H (T i) ∧ restricted H (M i) (T i) := by
  let B := energyBasis s
  let Q : Bands H (fun i : Set.range B.energy => i.val) :=
    fromLevels s Subtype.val_injective (Storage.cover B)
  refine ⟨fun i => pinch Q (M i),⟨kept Q M h,fun i =>
    ⟨conserved Q _ s,restriction Q _ s⟩⟩,?_⟩
  intro T g
  exact funext fun i => unique Q (h.1 i) (g.1.1 i) (g.2 i).1 (g.2 i).2

variable {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {J : Operator (X × I)} (s : SymmetricOp J)
variable {M : L → Operator X} (h : POVM M)

theorem Rule.read_both (s : SymmetricOp J) (h : POVM M) :
    ∃ T : A × L → Operator (X × I), POVM T ∧ (∀ z, Commute J (T z)) ∧
      ∀ e U, Eigen J e U → ∀ k j,
        mean (T (k,j)) U = R.prob k * mean (M j) (R.slice b k U) := by
  obtain ⟨T,⟨t,g⟩,_⟩ := conserved_measurement s (R.povm b M h)
  exact ⟨T,t,fun z => (g z).1,fun e U p k j => ((g (k,j)).2 e U p).trans (R.law b M k j U)⟩

end ClockNetwork.FiniteDial
