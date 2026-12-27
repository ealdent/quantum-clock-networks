import Formal.ClockOnsetWitness

/-!
The same stationary bit gives opposite answers at zero and a nonzero contrast inside any prescribed earlier interval, on a single complete conserved readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Storage Reservoir FiniteDial
local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ
local notation "V" => Stationary.attach φ ψ Q h k
include s h k

theorem hidden (hd : 2 ≤ d) {a x y : ℝ} (j : a ≠ 0) (u : x < y) (v : y ≤ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule Spectrum.levels a A)
      (W : HiddenBit.Twins F K P b) (T : A × ZMod 2 → Operator (S × Fin 28)),
      Fintype.card A ≤ 1491 ∧ Function.Injective R.time ∧ POVM T ∧
      (∀ z, Commute (taggedLaw φ ψ Q a) (T z)) ∧
      Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
      HiddenBit.LocalEquals (V W.u) (V W.v) ∧ Reports R F B b (choice P) T ∧
      ∃ i l, R.time i = 0 ∧ 1/555770 ≤ R.prob i ∧ R.separates b B P W.u W.v i ∧
        R.time l < R.time i ∧ Earlier R x y l ∧
        mean (T (l,0)) (V W.u) ≠ mean (T (l,0)) (V W.v) := by
  obtain ⟨W⟩ := HiddenBit.clock φ ψ Q s h k hd
  have g := Offset.conserves Q s d
  have e : SymmetricOp K := Offset.symmetric _ _ _ _
  obtain ⟨A,m,R,z,o,r,_,_,⟨i,t,n⟩,f⟩ := probe B b (lift_sym _ g.herm) e
    (Offset.commutes _ _ _ g φ ψ).symm j u 0
  obtain ⟨T,d',p,q,y'⟩ := f _ (choice P) (binary sharp)
  have l := y' b b W.u W.v W.first W.second 0 0
  obtain ⟨l,z,w⟩ := l (by
    simp only [Stationary.start,choice,if_true,W.on,W.off]
    exact one_ne_zero)
  exact ⟨A,m,R,W,T,o,r,d',p,tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,
    W.equal.local_eq B e,q,i,l,t,n,R.record b B e sharp W t,
    z.1.2.trans_le (v.trans_eq t.symm),z,w⟩

end ClockNetwork.Onset
