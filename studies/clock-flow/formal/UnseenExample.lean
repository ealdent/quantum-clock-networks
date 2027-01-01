import ClockFlow.UnseenFixed
import ClockFlow.PairedBoundary

/-! The qubit failing the independent comparison on the original
system passes the hidden test on one common purification. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

variable {P Q : Operator I}
open Repeat
open Coherence (mixedBit mixed_ok)
open Paired (sample sample_ok)

theorem trace_pair (p : IsStarProjection P) (q : IsStarProjection Q)
    (c : Commute Q R) (U : Operator I) : scalarQuiet (archive (Twin.record P Q U) R) := by
  rintro ⟨a,b⟩ ⟨g,d⟩ n
  rw [built]
  change trace (bit P b*U*bit Q a*R*(bit P d*U*bit Q g)ᴴ)=0
  rw [conjTranspose_mul,conjTranspose_mul,show (bit P d)ᴴ=bit P d from (Twin.sharp_bit p d).isSelfAdjoint,
    show (bit Q g)ᴴ=bit Q g from (Twin.sharp_bit q g).isSelfAdjoint]
  by_cases h : a=g
  · have z : d≠b := fun e => n (by rw [h,e])
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]
    simp only [← Matrix.mul_assoc,Twin.mutually_exclusive p z,Matrix.zero_mul,trace_zero]
  rw [Matrix.mul_assoc (_*_*_) R,Matrix.mul_assoc (_*U) (bit Q a),
    ← Matrix.mul_assoc (bit Q a) R,(Twin.quiet_bit c a).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bit Q a) (bit Q g),Twin.mutually_exclusive q h]
  simp

theorem reversal :
    ¬Partition.single sample mixedBit ∧
    GroundRelation.density (common mixedBit) ∧
    ∃ C : (Bool × Bool) → Operator (Fin 2 × Fin 2),
      Sharp C ∧ matchesAll C (common mixedBit) Paired.observed := by
  have q : scalarQuiet (archive sample mixedBit) :=
    trace_pair Recall.north_proj Paired.transverse_ok (Coherence.mixed_still _) _
  obtain ⟨s,C,c,h,_⟩ := same_source mixed_ok (Paired.sequence_total _ _)
    (unitary _).one_mem (Commute.one_left _) sample_ok q
  exact ⟨Paired.no_fit,s,C,c,h⟩

end ClockFlow.Unseen
