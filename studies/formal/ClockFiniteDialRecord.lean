import Formal.ClockFiniteDialStatistics

/-!
The system and marker receive one fixed measurement. Each coordinate
of its classical output alone is blind. Comparing the coordinates
detects the difference between the two stationary inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {X : Type} [Fintype X] {F K P : Operator X} (B : Bands K E)

open Stationary Storage Reservoir
namespace Rule

def separates (P : Operator X) (u v : X → ℂ) (q : A) :=
  let p := R.table b B P u
  let n := R.table b B P v
  (∀ k, ∑ m, p k m = R.prob k) ∧ (∀ k, ∑ m, n k m = R.prob k) ∧
  (∀ m, ∑ k, p k m = ∑ k, n k m) ∧
  p q 0 = R.prob q ∧ n q 0 = 0 ∧ success p n q = 1/2 + R.prob q

theorem record (s : SymmetricOp K) (p : Sharp P) (W : HiddenBit.Twins F K P b)
    {q : A} (z : R.time q = 0) : R.separates b B P W.u W.v q := by
  refine ⟨R.row b B s p W.one,R.row b B s p W.two,?_,?_,?_,R.advantage b B s p W z⟩
  · intro m
    rw [column,column]
    exact (W.equal.local_eq B s).1 _
  · rw [at_zero _ _ _ z,W.on,mul_one]
  rw [at_zero _ _ _ z,W.off,mul_zero]

theorem experiment (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
    (p : Sharp P) (W : HiddenBit.Twins F K P b) (h : a ≠ 0) {q : A} (z : R.time q = 0) :
    let U := mark B W.u
    let V := mark B W.v
    let J := Stationary.joint F K E a
    R.separates b B P W.u W.v q ∧ Eigen J b U ∧ Eigen J b V ∧ HiddenBit.LocalEquals U V ∧
    HiddenBit.Same (Witness.joined (F+(a:ℂ) • K) 0) U V ∧
    HiddenBit.Same (Witness.joined 0 (counter E a)) U V ∧
    ∃ T : A × ZMod 2 → Operator (X × I), POVM T ∧ (∀ z, Commute J (T z)) ∧
      ∀ u, Eigen F b u → ∀ k m, mean (T (k,m)) (mark B u) = R.table b B P u k m := by
  have w := c.add_left ((Commute.refl _).smul_left (a:ℂ))
  obtain ⟨T,t,g,e⟩ := R.sample_joint b B f s c (binary p)
  exact ⟨R.record b B s p W z,Stationary.stationary B a f c W.first,
    Stationary.stationary B a f c W.second,W.equal.local_eq B s,
    (W.full a h).left_energy B (combined f s a) w,W.equal.right_energy B s h,
    T,t,g,fun u j => e b u j⟩

end Rule

end ClockNetwork.FiniteDial
