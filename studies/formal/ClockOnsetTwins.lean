import Formal.ClockOnsetRemote

/-!
When the whole light marginal is identical, no middle group is
needed. An earlier light event alone retains a contrast of
exactly 1/745 in the stationary hidden-bit construction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Reservoir FiniteDial
local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ
local notation "V" => Stationary.attach φ ψ Q h k
include s h k

theorem witnesses (hd : 2 ≤ d) {a z : ℝ} (j : a ≠ 0) (v : z ≤ 0) :
    ∃ (Y : Type) (_ : Fintype Y) (R : Rule levels a (Option Y))
      (W : HiddenBit.Twins F K P b) (T : Option Y × ZMod 2 → Operator (S × Fin 28)),
      Fintype.card (Option Y) ≤ 746 ∧ Function.Injective R.time ∧
      R.time none = 0 ∧ R.prob none = 1/745 ∧ (∀ i, R.time (some i) < z) ∧
      POVM T ∧ (∀ y, Commute (taggedLaw φ ψ Q a) (T y)) ∧
      Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
      HiddenBit.LocalEquals (V W.u) (V W.v) ∧ Reports R F B b (choice P) T ∧
      R.separates b B P W.u W.v none ∧
      (∑ i, mean (T (some i,0)) (V W.v)) - (∑ i, mean (T (some i,0)) (V W.u)) = 1/745 := by
  obtain ⟨Y,m,D,o,r⟩ := echo j 0 z
  obtain ⟨W⟩ := HiddenBit.clock φ ψ Q s h k hd
  have g := Offset.conserves Q s d
  have e : SymmetricOp K := Offset.symmetric _ _ _ _
  obtain ⟨T,c,p,l⟩ := D.readout.sample_joint b B (lift_sym _ g.herm) e
    (Offset.commutes _ _ _ g φ ψ).symm (binary (sharp (d:=d) (X:=Bank d X)))
  have f := D.readout.record b B e sharp W (q:=none) rfl
  refine ⟨Y,m,D.readout,W,T,?_,D.injective (fun i => (r i).trans_le v),rfl,rfl,r,c,p,
    tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,
    W.equal.local_eq B e,l,f,?_⟩
  · rw [Fintype.card_option]
    omega
  have y := f.2.2.1 0
  rw [Fintype.sum_option,Fintype.sum_option,f.2.2.2.1,f.2.2.2.2.1,zero_add] at y
  change (∑ i, mean (T (some i,0)) (mark B W.v)) -
    (∑ i, mean (T (some i,0)) (mark B W.u)) = D.readout.prob none
  simp only [l b _ W.first,l b _ W.second]
  exact sub_eq_iff_eq_add.mpr y.symm

end Past

end ClockNetwork.Onset
