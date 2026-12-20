import Formal.ClockDensityLaw

/-!
A fixed stationary input supports every prescribed finite pattern
of interior conditional lamp probabilities, in order, with a single
measurement per pattern. Each selected label has an explicit lower
probability. All other outcomes remain in the measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
open Stationary Storage
local notation "S" => Space d (Bank d X)
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ

open FiniteDial Reservoir
include s h k

theorem pattern (hd : 2 ≤ d) {a : ℝ} (j : a ≠ 0) :
    ∃ u : S → ℂ, weight u = 1 ∧ Eigen (free G d) b u ∧ P u = u ∧
      Eigen (taggedLaw φ ψ Q a) b (Stationary.attach φ ψ Q h k u) ∧
      ∀ (n : ℕ) (_ : NeZero n) (r : Fin n → ℝ), (∀ i, r i ∈ Set.Ioo (0:ℝ) 1) →
        ∀ T m : ℝ, 0 ≤ m →
        ∃ (A : Type) (_ : Fintype A) (R : Rule Spectrum.levels a A)
          (Y : A × ZMod 2 → Operator (S × Fin 28)) (x : Fin n → A),
          Fintype.card A ≤ 745*n ∧ Function.Injective R.time ∧ POVM Y ∧
          (∀ z, Commute (taggedLaw φ ψ Q a) (Y z)) ∧
          (∀ i, T < R.time (x i)) ∧ (∀ i l, i < l → R.time (x i)+m < R.time (x l)) ∧
          (∀ i, 1/(745*(n:ℝ)) ≤ R.prob (x i)) ∧
          (∀ v, weight v = 1 → Eigen (free G d) b v → ∀ i,
            let V := Stationary.attach φ ψ Q h k v
            (∑ l, mean (Y (i,l)) V) = R.prob i ∧
            mean (Y (i,0)) V = R.prob i * mean P (Stationary.flow B a b (R.time i) v)) ∧
          ∀ i, mean (Y (x i,0)) (Stationary.attach φ ψ Q h k u) = R.prob (x i) * r i := by
  obtain ⟨u,w,e,l,y,g⟩ := clock φ ψ Q s h k hd j
  refine ⟨u,w,e,l,y,?_⟩
  intro n nz r p T m d
  obtain ⟨A,f,R,q,i,x,v,z,t,c⟩ := include_readings j g r p T d
  obtain ⟨Y,o,bh,a⟩ := law φ ψ Q s h k R
  refine ⟨A,f,R,Y,x,q,i,o,bh,v,z,t,a,?_⟩
  intro i
  exact (a u w e _).2.trans (congrArg (R.prob (x i) * ·) (c i))

end ClockNetwork.Density
