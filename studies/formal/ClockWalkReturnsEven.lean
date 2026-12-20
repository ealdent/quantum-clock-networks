import Formal.ClockWalkReturnsSpin

/-!
Even products commute with the orthogonal partner operation. Fixing a single nonzero amplitude then forces an even product to fix the blank exactly.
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


theorem partner_neg (z : Qubit) : partner (-z) = -partner z := by
  funext i
  fin_cases i <;> simp [partner]

theorem sign (p : Probe M n) (u : List E) (z : Qubit) :
    productOf M u *ᵥ partner z =
      ((-1:ℂ)^u.length) • partner (productOf M u *ᵥ z) := by
  induction u with
  | nil => rw [nil,start_value,start_value,List.length_nil,pow_zero,one_smul]
  | cons i w ih =>
    rw [FreeClock.step,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,
      exchange p,List.length_cons,pow_succ,mul_smul,neg_one_smul]

theorem combine (z : Qubit) :
    conj (z 0) • z - z 1 • partner z = (ClockNetwork.weight z : ℂ) • home := by
  funext i
  fin_cases i <;> simp [partner,home,ClockNetwork.weight,Fin.sum_univ_two,Complex.normSq_eq_conj_mul_self] <;> ring

theorem restores (p : Probe M n) (e : Even u.length)
    (j : z₀ ≠ 0) (a : productOf M u *ᵥ z₀ = z₀) :
    productOf M u *ᵥ home = home := by
  have b := sign p u z₀
  rw [a,e.neg_one_pow,one_smul] at b
  have d : (ClockNetwork.weight z₀ : ℂ) ≠ 0 := by
    rw [Ne,Complex.ofReal_eq_zero,weight_zero]
    exact j
  apply smul_right_injective _ d
  dsimp only
  rw [← Matrix.mulVec_smul,← combine,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_smul,a,b]

end ClockNetwork.WalkReturns
