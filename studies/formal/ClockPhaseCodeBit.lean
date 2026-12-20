import Formal.ClockPhaseCodeSupremum

/-!
Translate the sharp supremum into an ordered physical readout
of the stationary bit. The decoder uses the lamp directly at the
target and reverses the lamp on every earlier label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
open Onset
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

theorem bit (hd : 2 ≤ d) {a z p : ℝ} (j : a ≠ 0) (v : z ≤ 0) (u : 0 < p) (m : p < 1/28) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (q : A)
      (W : HiddenBit.Twins F K P b) (T : A × ZMod 2 → Operator (S × Fin 28)),
      Fintype.card A ≤ 746 ∧ Function.Injective R.time ∧
      R.time q = 0 ∧ R.prob q = p ∧ (∀ i, i ≠ q → R.time i < z) ∧
      POVM T ∧ (∀ y, Commute (taggedLaw φ ψ Q a) (T y)) ∧
      Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
      HiddenBit.LocalEquals (V W.u) (V W.v) ∧ Reports R F B b (choice P) T ∧
      R.separates b B P W.u W.v q ∧
      success (R.table b B P W.u) (R.table b B P W.v) q = 1/2 + p ∧
      (∑ i ∈ univ.erase q, mean (T (i,0)) (V W.v)) -
        (∑ i ∈ univ.erase q, mean (T (i,0)) (V W.u)) = p := by
  obtain ⟨A,y,R,q,r,f,o,w,n⟩ := PhaseCode.one j u m v
  obtain ⟨W⟩ := HiddenBit.clock φ ψ Q s h k hd
  have g := Offset.conserves Q s d
  have e : SymmetricOp K := Offset.symmetric _ _ _ _
  obtain ⟨T,c,l,x⟩ := R.sample_joint b B (lift_sym _ g.herm) e
    (Offset.commutes _ _ _ g φ ψ).symm (binary (Storage.sharp (d:=d) (X:=Bank d X)))
  have i := R.record b B e sharp W o
  refine ⟨A,y,R,q,W,T,r,f,o,w,n,c,l,tag_energy φ ψ Q a s h k W.first,
    tag_energy φ ψ Q a s h k W.second,W.equal.local_eq B e,x,i,?_,?_⟩
  · rw [← w]
    exact i.2.2.2.2.2
  have d := i.2.2.1 0
  rw [← add_sum_erase _ _ (mem_univ q),← add_sum_erase _ (fun i => R.table b B P W.v i 0)
    (mem_univ q),i.2.2.2.1,i.2.2.2.2.1,zero_add,w] at d
  change (∑ i ∈ univ.erase q, mean (T (i,0)) (mark B W.v)) -
    (∑ i ∈ univ.erase q, mean (T (i,0)) (mark B W.u)) = p
  simp only [x b _ W.first,x b _ W.second]
  exact sub_eq_iff_eq_add.mpr d.symm

end ClockNetwork.PhaseCode
