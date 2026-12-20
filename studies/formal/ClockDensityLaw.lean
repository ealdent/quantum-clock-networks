import Formal.ClockDensityInclude

/-!
A single joint measurement implements every row of a prescribed
time rule on the stationary code. Summing a row gives its probability,
and the first column contains the conditional lamp signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
open Stationary Storage Witness Reservoir
local notation "S" => Space d (Bank d X)
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ

open FiniteDial Witness Reservoir
include s h k
theorem law {a : ℝ} {A : Type} [Fintype A] (R : Rule Spectrum.levels a A) :
    ∃ T : A × ZMod 2 → Operator (S × Fin 28), POVM T ∧
      (∀ z, Commute (taggedLaw φ ψ Q a) (T z)) ∧
      ∀ u, weight u = 1 → Eigen (free G d) b u → ∀ i,
        let U := Stationary.attach φ ψ Q h k u
        (∑ m, mean (T (i,m)) U) = R.prob i ∧
        mean (T (i,0)) U = R.prob i * mean P (Stationary.flow B a b (R.time i) u) := by
  have g := Offset.conserves Q s d
  have v : SymmetricOp K := Offset.symmetric _ _ _ _
  obtain ⟨T,j,l,q⟩ := R.sample_joint b B (lift_sym _ g.herm) v
    (Offset.commutes _ _ _ g φ ψ).symm (binary (show Storage.Sharp P from Storage.sharp))
  refine ⟨T,j,l,fun u n c i => ?_⟩
  have z (m : ZMod 2) : mean (T (i,m)) (Stationary.attach φ ψ Q h k u) =
      R.table b B P u i m := q b u c i m
  exact ⟨(sum_congr rfl (fun m _ => z m)).trans (R.row b B v Storage.sharp n i),
    by simpa only [Rule.table,choice,if_true] using z 0⟩

end ClockNetwork.Density
