import Formal.ClockFiniteDialReading

/-!
One physical measurement returns a time label and a system answer.
Its time distribution is independent of the system state, but its
conditional answers follow the clock Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Stationary Reservoir

variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

local notation "S" => Space d (Bank d X)
local notation "b" => Register.total d δ
include s h k

theorem clock {a : ℝ} (j : a ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule Spectrum.levels a A),
      (28 ≤ Fintype.card A ∧ Fintype.card A ≤ 745) ∧
      Function.Injective R.time ∧ (∀ i, R.time i ∈ Set.Icc 0 (length (gap a) univ)) ∧
      POVM (R.read b) ∧
      ∀ (L : Type) (_ : Fintype L) (M : L → Operator S), POVM M →
        ∃ T : A × L → Operator (S × Fin 28), POVM T ∧ (∀ z, Commute (taggedLaw φ ψ Q a) (T z)) ∧
          ∀ u, Eigen (free G d) b u → ∀ i,
            (∑ m, mean (T (i,m)) (Stationary.attach φ ψ Q h k u)) = R.prob i * weight u ∧
            ∀ m, mean (T (i,m)) (Stationary.attach φ ψ Q h k u) =
              R.prob i * mean (M m) (Stationary.flow (bands φ ψ Q h k) a b (R.time i) u) := by
  obtain ⟨A,z,R,r,y,l⟩ := clock_rule j
  refine ⟨A,z,R,⟨by simpa only [Fintype.card_fin] using R.at_least,r⟩,y,l,R.measurement _,?_⟩
  intro L _ M e
  let B := bands φ ψ Q h k
  have w := Offset.conserves Q s d
  have t : SymmetricOp (prepTerm φ ψ Q) := Offset.symmetric _ _ _ _
  obtain ⟨T,v,c,f⟩ := R.sample_joint b B (lift_sym _ w.herm) t
    (Offset.commutes _ _ _ w φ ψ).symm e
  refine ⟨T,v,c,fun u p i => ⟨?_,f b u p i⟩⟩
  exact (sum_congr rfl fun m _ => f b u p i m).trans (R.label_law b B t e u i)

end ClockNetwork.FiniteDial
