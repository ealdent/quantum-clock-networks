import ClockFlow.StaticFree

/-! Keep any specified system intact. The new qubit is neutral and the original system has the same marginal in the enlarged stationary description. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator
open Recall (effect)
variable {c : T → ℝ}
open scoped Kronecker
open Recall (north north_proj Qubit)
open MirrorOrder (here)
open Separated (remote)
variable {J : Type*} [Fintype J] [DecidableEq J] {S : Operator J}

theorem tensor (r : density R) (s : density S) : density (R ⊗ₖ S) := by
  constructor
  · have h := posSemidef_self_mul_conjTranspose (CFC.sqrt R ⊗ₖ CFC.sqrt S)
    rwa [conjTranspose_kronecker,← mul_kronecker_mul,Repeat.root_gram r.1.nonneg,
      Repeat.root_gram s.1.nonneg] at h
  rw [trace_kronecker,r.2,s.2,one_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem reduce_tensor (R : Operator I) (s : density S) : Unseen.forget (R ⊗ₖ S)=R := by
  ext i j : 1
  simp only [Unseen.forget,of_apply,kroneckerMap_apply,← mul_sum]
  change R i j*trace S=R i j
  rw [s.2,mul_one]

omit [DecidableEq J] in
theorem sharp_right (I : Type*) [Fintype I] [DecidableEq I] (h : IsStarProjection S) :
    IsStarProjection (remote I S) := by
  refine ⟨?_,?_⟩
  · change remote I S*remote I S=remote I S
    rw [MirrorOrder.remote_mul,show S*S=S from h.isIdempotentElem]
  change (remote I S)ᴴ=remote I S
  rw [remote,conjTranspose_kronecker,conjTranspose_one,show Sᴴ=S from h.isSelfAdjoint]

theorem extend (r : R ∈ states H P) (h : ∀ t, p t ∈ Set.Icc (0:ℝ) 1) :
    R ⊗ₖ north ∈ states (fun g => here (Fin 2) (H g)) (fun g => here (Fin 2) (P g)) ∧
    Unseen.forget (R ⊗ₖ north)=R ∧
    ∃ F : T → Operator (I × Fin 2), (∀ t, IsStarProjection (F t)) ∧
      (∀ t A, Commute (here (Fin 2) A) (F t)) ∧
      ∀ t, dot (R ⊗ₖ north) (F t)=p t := by
  refine ⟨⟨tensor r.1 pure,?_⟩,reduce_tensor R pure,fun t => remote I (probe (p t)),
    fun t => sharp_right I (sharp (h t)),fun t A => MirrorOrder.separate A _,?_⟩
  · intro g
    dsimp only [here]
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,r.2]
  intro t
  dsimp only [remote]
  rw [dot,← mul_kronecker_mul,Matrix.mul_one,trace_kronecker,r.1.2,one_mul]
  exact chance _

end ClockFlow.StaticTest
