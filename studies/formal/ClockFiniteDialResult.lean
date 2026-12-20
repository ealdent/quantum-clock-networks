import Formal.ClockFiniteDialRecord

/-!
The actual clock with at least two ticks admits the same fixed joint
measurement for every input of the chosen free energy. A simple
classical comparison beats chance by at least one over 745.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Storage Reservoir

local notation "S" => Space d (Bank d X)
local notation "b" => Register.total d δ
local notation "B" => bands φ ψ Q h k
local notation "P" => lamp d (Bank d X)

include s h k
theorem one_test (hd : 2 ≤ d) {a : ℝ} (j : a ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule Spectrum.levels a A) (q : A)
      (W : HiddenBit.Twins (free G d) (prepTerm φ ψ Q) P b),
      Fintype.card A ≤ 745 ∧ Function.Injective R.time ∧ R.time q = 0 ∧
      (∀ i j, |a| * (R.time i - R.time j) ≤ 2498098455880/10^9) ∧
      R.separates b B P W.u W.v q ∧
      1/2+1/745 ≤ success (R.table b B P W.u) (R.table b B P W.v) q ∧
      ∃ T : A × ZMod 2 → Operator (S × Fin 28), POVM T ∧
        (∀ z, Commute (taggedLaw φ ψ Q a) (T z)) ∧
        ∀ u, Eigen (free G d) b u → ∀ i m, mean (T (i,m)) (Stationary.attach φ ψ Q h k u) =
          R.table b B P u i m := by
  obtain ⟨A,l,R,q,w,y,v,p,r⟩ := anchor j
  obtain ⟨W⟩ := HiddenBit.clock φ ψ Q s h k hd
  have g := Offset.conserves Q s d
  obtain ⟨e,_,_,_,_,_,m⟩ := R.experiment b B (lift_sym _ g.herm)
    (Offset.symmetric _ _ _ _) (Offset.commutes _ _ _ g φ ψ).symm sharp W j v
  exact ⟨A,l,R,q,W,w,y,v,r,e,(add_le_add_left p (1/2)).trans_eq e.2.2.2.2.2.symm,m⟩

end ClockNetwork.FiniteDial
