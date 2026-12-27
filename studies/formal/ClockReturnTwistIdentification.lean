import Formal.ClockReturnTwistHadamard

/-!
Identify the real and phase-modified gates in ordinary coordinates with the abstract splitter by one signed permutation matrix.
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

theorem real_map (n : ℕ) (a : ℝ) :
    change n * step n a a (-1) = realStep n a * change n := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  cases j with
  | none =>
    change _ *ᵥ (_ *ᵥ extra n) = _ *ᵥ (_ *ᵥ extra n)
    rw [LateSign.exit_step,Matrix.mulVec_smul,Matrix.mulVec_sub,
      Matrix.mulVec_smul,Matrix.mulVec_smul,pointed,zero,Matrix.mulVec_neg,return_zero]
    module
  | some i =>
    rcases i with ⟨i,p⟩
    by_cases k : i=n
    · subst i
      change _ *ᵥ (_ *ᵥ endMode n) = _ *ᵥ (_ *ᵥ endMode n)
      rw [last_step,last,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        pointed,zero,return_one,smul_neg,sub_eq_add_neg]
    rw [LateSign.shift a a (-1) (show i < n by omega),value,value,vector,vector,
      advances _ (by omega)]

theorem mark_map (n : ℕ) (w : ℂ) :
    change n * diagonal (atLast n w) = diagonal (mark n w) * change n := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,diagonal_action,
    Matrix.mulVec_smul,value]
  cases j with
  | none =>
    rw [vector,atLast,one_smul,Matrix.mulVec_neg,diagonal_action,mark,
      if_neg (by simp),one_smul]
  | some i =>
    rcases i with ⟨i,p⟩
    rw [vector,atLast,diagonal_action,mark]
    by_cases e : i=n
    · subst i
      rw [if_pos rfl,show descending n ⟨n,p⟩ = 1 from bottom n,if_pos rfl]
    rw [if_neg e,if_neg (outside (by omega))]

local instance (priority := 2000) (n : ℕ) : DecidableEq (Index n) :=
  fun i j => Classical.propDecidable (i=j)

theorem identification (n : ℕ) (a : ℝ) (w : ℂ) :
    Carries (twisted n a a w) (start n) (phased n a w) (ket (high n)) (change n) 1 := by
  refine ⟨orthonormal n,finish ?_ (orthonormal n),map_one _,pointed n,?_⟩
  · rw [LateSign.size,Fintype.card_fin]
  rw [twisted,phased,one_smul,← Matrix.mul_assoc,real_map,Matrix.mul_assoc,mark_map,
    Matrix.mul_assoc]

end ClockNetwork.ReturnTwist
