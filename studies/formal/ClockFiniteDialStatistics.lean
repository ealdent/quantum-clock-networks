import Formal.ClockFiniteDialDecode
import Formal.ClockHiddenBitExchange

/-!
Measure the same binary observable at every marker reading.
The label alone has its specified probability. Discarding that
label gives the original system marginal of the marked state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {X : Type} [Fintype X] {F K P : Operator X} (B : Bands K E)

open Stationary Storage Witness
namespace Rule
def table (P : Operator X) (u : X → ℂ) : Results A :=
  fun k m => R.prob k * mean (choice P m) (Stationary.flow B a b (R.time k) u)

theorem row (s : SymmetricOp K) (q : Sharp P) {u : X → ℂ} (n : weight u = 1) (k : A) :
    ∑ m, R.table b B P u k m = R.prob k := by
  exact (R.label_law b B s (binary q) u k).trans (by rw [n,mul_one])

theorem column (u : X → ℂ) (m : ZMod 2) :
    ∑ k, R.table b B P u k m = mean (joined (choice P m) 0) (mark B u) := by
  simpa only [table,at_time] using R.forget b (choice P m) (mark B u)

theorem at_zero {k : A} (z : R.time k = 0) (u : X → ℂ) :
    R.table b B P u k 0 = R.prob k * mean P u := by
  simp only [table,z,Stationary.start,choice,if_true]

theorem advantage (s : SymmetricOp K) (q : Sharp P) (W : HiddenBit.Twins F K P b)
    {k : A} (z : R.time k = 0) :
    success (R.table b B P W.u) (R.table b B P W.v) k = 1/2 + R.prob k := by
  apply decode k R.total (R.row b B s q W.one) (R.row b B s q W.two)
  · intro m
    rw [column,column]
    exact (W.equal.local_eq B s).1 _
  · rw [at_zero _ _ _ z,W.on,mul_one]
  rw [at_zero _ _ _ z,W.off,mul_zero]
end Rule

end ClockNetwork.FiniteDial
