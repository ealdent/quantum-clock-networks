import Formal.ClockWalkReturnsGenerators

/-!
Even consistency makes every nonempty reduced return equal. Conversely, a unique nonempty generator among both edge orientations gives a nonzero common vector.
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

variable {W : V → List E}

theorem product_equal (p : Probe M n) :
    productOf M u = productOf M v ↔ reduce u = reduce v := by
  constructor
  · intro e
    have b := congrArg (fun A : Mat Bit => ray (A *ᵥ home)) e
    dsimp only at b
    rw [← collapse (controls p) u,← collapse (controls p) v,test_column,test_column,
      WalkProbe.rays p (WalkClock.clean _) (WalkClock.clean _)] at b
    exact b
  intro e
  rw [← collapse (controls p) u,← collapse (controls p) v,e]

theorem right_one {Y : Type} [Fintype Y] (A : Mat Y) : A * 1 = A := mul_one _

theorem odd_same (p : Probe M n) (h : EvenClosed G r)
    (a : Walk G r r u) (b : Walk G r r v) (i : reduce u ≠ []) (j : reduce v ≠ []) :
    reduce u = reduce v := by
  have e := Nat.not_even_iff_odd.mp (mt (h a) i)
  have f := Nat.not_even_iff_odd.mp (mt (h b) j)
  have d := h (joinWalk b a) (by rw [List.length_append]; exact e.add_odd f)
  have g := h (joinWalk b b) (by rw [List.length_append]; exact f.add_odd f)
  have c := (product_equal p).mpr (d.trans g.symm)
  rw [FreeClock.append,FreeClock.append] at c
  apply (product_equal p).mp
  have w := congrArg (· * (productOf M v)ᴴ) c
  dsimp only at w
  rw [mul_assoc,mul_assoc,inverse (sends (controls p) v),right_one,right_one] at w
  exact w

theorem reverse_nonempty (p : Probe M n) (b : reduce u ≠ []) : reduce u.reverse ≠ [] := by
  intro d
  have h := congrArg Matrix.conjTranspose ((product_equal p).mpr
    (show reduce u.reverse = reduce ([] : List E) from d))
  rw [← reversal (controls p),← reversal (controls p),List.reverse_reverse,List.reverse_nil] at h
  exact b ((product_equal p).mp h)

theorem fixed_point (p : Probe M n) (b : reduce u ≠ []) (a : reduce u = reduce u.reverse) :
    ∃ z : Qubit, z ≠ 0 ∧ productOf M u *ᵥ z = z := by
  have e := (product_equal p).mpr a
  rw [reversal (controls p)] at e
  have d := inverse (sends (controls p) u)
  rw [← e] at d
  refine ⟨productOf M u *ᵥ home + home,fun h => ?_,?_⟩
  · have j := eq_neg_of_add_eq_zero_left h
    rw [← collapse (controls p),test_column] at j
    exact WalkProbe.nontrivial p.test (WalkClock.clean u) b
      ((congrFun j 1).trans (by simp [home]))
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,d,start_value,add_comm]

end ClockNetwork.WalkReturns
