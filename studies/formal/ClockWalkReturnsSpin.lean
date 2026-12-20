import Formal.ClockFreeClockResult

/-!
For a detecting qubit family, every elementary involution is a traceless Hermitian matrix. It anticommutes with the operation sending a pure qubit to its orthogonal partner.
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


def partner (z : Qubit) : Qubit := ![-conj (z 1),conj (z 0)]

theorem hermitian (p : Probe M n) (i : E) : (M i)ᴴ = M i := by
  have h : (M i)ᴴ * M i = 1 := by
    have s := p.unitary i
    unfold BasisChange at s
    rw [s]
    congr!
  calc
    _ = (M i)ᴴ * (M i * M i) := by rw [p.involutive,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem entry (p : Probe M n) (i : E) : M i 1 0 ≠ 0 := by
  have b := WalkProbe.nontrivial p.test (u:=[i]) (.singleton _) (by simp)
  simpa [act,Matrix.mulVec,home,dotProduct,Fin.sum_univ_two] using b

theorem traceless (p : Probe M n) (i : E) : M i 1 1 = -M i 0 0 := by
  have a := congrArg (fun B : Mat Bit => B 1 0) (p.involutive i)
  simp [Matrix.mul_apply,Fin.sum_univ_two] at a
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show M i 1 0 * (M i 1 1 + M i 0 0) = 0 by
    linear_combination a)).resolve_left (entry p i)

theorem exchange (p : Probe M n) (i : E) (z : Qubit) :
    M i *ᵥ partner z = -partner (M i *ᵥ z) := by
  have h (a b : Bit) : conj (M i a b) = M i b a :=
    congrArg (fun B : Mat Bit => B b a) (hermitian p i)
  funext a
  fin_cases a <;>
    simp [Matrix.mulVec,partner,dotProduct,Fin.sum_univ_two,h,traceless p i]
  ring

end ClockNetwork.WalkReturns
