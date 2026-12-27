import Formal.ClockWalkReturnsEven

/-!
For a returning word of odd length whose square is trivial, either the symmetrized blank or its orthogonal partner is a nonzero invariant vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkReturns
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open FreeClock
variable {z₀ : Qubit}


theorem empty_iff (p : Probe M n) :
    productOf M u *ᵥ home = home ↔ reduce u = [] := by
  rw [← collapse (controls p),test_column]
  constructor
  · intro a
    by_contra e
    exact WalkProbe.nontrivial p.test (WalkClock.clean u) e (congrFun a 1)
  intro b
  rw [b,act]

theorem trivial (p : Probe M n) (a : reduce u = []) (z : Qubit) :
    productOf M u *ᵥ z = z := by
  rw [← collapse (controls p),a,nil,start_value]

theorem odd_fixed (p : Probe M n) (e : Odd u.length) (a : reduce (u ++ u) = []) :
    ∃ z : Qubit, z ≠ 0 ∧ productOf M u *ᵥ z = z := by
  have h := trivial p a home
  rw [FreeClock.append,← Matrix.mulVec_mulVec] at h
  by_cases j : productOf M u *ᵥ home + home = 0
  · refine ⟨partner home,fun b => ?_,?_⟩
    · have w := congrFun b 1
      simp [partner,home] at w
    rw [sign p u,e.neg_one_pow,neg_one_smul,eq_neg_of_add_eq_zero_left j,partner_neg,neg_neg]
  exact ⟨_,j,by rw [Matrix.mulVec_add,h,add_comm]⟩

end ClockNetwork.WalkReturns
