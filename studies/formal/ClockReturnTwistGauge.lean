import Formal.ClockReturnTwistPhase

/-!
Rephasing the numbered modes moves the phase on the last input into the extra mode. The start vector is fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def endMode (n : ℕ) := ket (some (Fin.last n))

theorem last_step (n : ℕ) (a b : ℝ) (z : ℂ) :
    step n a b z *ᵥ endMode n = (a:ℂ) • start n + (b:ℂ) • extra n := by
  have l : endMode n = LateSign.orbit n a b z n :=
    (LateSign.early a b z le_rfl).symm
  rw [l,← LateSign.wrap]
  exact (SignWindow.next _ _ _).symm

theorem begins (n : ℕ) (q : ℂ) :
    diagonal (angle n q) *ᵥ start n = start n := by
  rw [LateSign.start,diagonal_action]
  simp [angle,LateSign.head]

theorem additional (n : ℕ) (q : ℂ) :
    diagonal (angle n q) *ᵥ extra n = extra n := by
  rw [LateSign.extra,diagonal_action,angle,one_smul]

theorem turn (a b : ℝ) (k : q^(n+1)*w=1) :
    diagonal (angle n q) * step n a b (-q) =
      q • (twisted n a b w * diagonal (angle n q)) := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,twisted]
  cases j with
  | none =>
    change _ *ᵥ (_ *ᵥ extra n) = q • (_ *ᵥ (_ *ᵥ extra n))
    rw [additional,LateSign.exit_step,Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,
      Matrix.mulVec_smul,begins,additional,← Matrix.mulVec_mulVec,LateSign.extra,diagonal_action,
      atLast,one_smul,← LateSign.extra,LateSign.exit_step,smul_smul,mul_neg_one]
  | some j =>
    rcases j with ⟨j,h⟩
    rw [diagonal_action,Matrix.mulVec_smul,← Matrix.mulVec_mulVec,diagonal_action,
      Matrix.mulVec_smul,angle,atLast]
    by_cases r : j=n
    · subst j
      rw [if_pos rfl]
      change _ *ᵥ (_ *ᵥ endMode n) = q • q^n • w • (_ *ᵥ endMode n)
      rw [last_step,last_step,Matrix.mulVec_add,Matrix.mulVec_smul,
        Matrix.mulVec_smul,begins,additional,smul_smul,smul_smul,← pow_succ',k,one_smul]
    rw [if_neg r,one_smul,LateSign.shift a b (-q) (show j < n by omega),
      LateSign.shift a b (-1) (show j < n by omega),diagonal_action,angle,smul_smul,pow_succ']

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem gauge (a b : ℝ) (p : Complex.normSq q=1) (h : q^(n+1)*w=1) :
    Equivalent (step n a b (-q)) (start n) (twisted n a b w) (start n) := by
  have u := angles n p
  refine ⟨_,_,u,?_,p,begins n q,turn a b h⟩
  exact Matrix.mul_eq_one_comm.mp u

end ClockNetwork.ReturnTwist
