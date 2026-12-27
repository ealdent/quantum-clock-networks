import Formal.ClockPortPolyWitness

/-!
An antisymmetric polynomial vanishing at both endpoints has a factor x(1−x). Its quotient is antisymmetric even at the endpoints by polynomial cancellation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}
open CycleProbe (changeBasis)
variable {P Q : ℝ[X]}

def overlap (p : ℝ) := p*(1-p)
def skew (p : ℝ) := overlap p * (1-2*p)
def quadratic : ℝ[X] := X*(1-X)

theorem at_point (p : ℝ) : quadratic.eval p = overlap p := by
  simp [quadratic,overlap]

theorem degree_two : quadratic.natDegree = 2 := by
  have a : (1-X : ℝ[X]) = -(X-C 1) := by simp
  rw [quadratic,a,natDegree_mul X_ne_zero (neg_ne_zero.mpr (X_sub_C_ne_zero _)),
    natDegree_X,natDegree_neg,natDegree_X_sub_C]

theorem positive : quadratic ≠ 0 := by
  intro e
  have r := degree_two
  simp [e] at r

theorem Witness.factor (w : Witness (n+2) P) :
    ∃ Q : ℝ[X], P = quadratic * Q ∧ Q.natDegree ≤ n ∧
      ∀ p, Q.eval (1-p) = -Q.eval p := by
  obtain ⟨B,e⟩ := dvd_iff_isRoot.mpr (show P.IsRoot 0 from w.zero)
  rw [map_zero,sub_zero] at e
  have h := w.endpoints.2
  rw [e,eval_mul,eval_X,one_mul] at h
  obtain ⟨D,f⟩ := dvd_iff_isRoot.mpr (show B.IsRoot 1 from h)
  let Q := -D
  have k : P = quadratic * Q := by
    rw [e,f,quadratic,map_one]
    unfold Q
    ring
  refine ⟨Q,k,?_,?_⟩
  · by_cases z : Q=0
    · simp [z]
    have u := w.degree
    rw [k,natDegree_mul positive z,degree_two] at u
    omega
  have a : quadratic * Q.comp (1-X) = quadratic * (-Q) := by
    apply Polynomial.funext
    intro p
    have r := w.reverse p
    rw [k,eval_mul,eval_mul,at_point,at_point] at r
    rw [eval_mul,eval_mul,at_point,eval_comp,eval_sub,eval_one,eval_X]
    conv_rhs => rw [eval_neg,mul_neg]
    rw [show overlap (1-p) = overlap p by unfold overlap;ring] at r
    exact r
  have j := mul_left_cancel₀ positive a
  intro p
  simpa only [eval_comp,eval_sub,eval_one,eval_X,eval_neg] using congrArg (eval p) j

end ClockNetwork.PortPoly
