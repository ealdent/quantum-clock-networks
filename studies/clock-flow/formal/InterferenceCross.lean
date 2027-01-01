import ClockFlow.CommandClock

/-! Perfectly opposite answers after an insertion can leave no command interference on the notebook. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

def cross (K T : L → Operator I) (R : Operator I) : Operator L :=
  Matrix.of fun i j => trace (K i*R*(T j)ᴴ)

theorem switched (p : IsStarProjection A) (c : Commute A R) (k : U*A*R=(1-A)*U*R)
    (a b d : Bool) : trace (Twin.record A A U (a,b)*R*bit A d)=0 := by
  change trace (bit A b*U*bit A a*R*bit A d)=0
  by_cases h : a=d
  · subst d
    by_cases m : a=b
    · subst b
      have n : a≠(!a) := by cases a <;> decide
      rw [Matrix.mul_assoc (bit A a) U,Matrix.mul_assoc (bit A a) (U*bit A a),
        Twin.reversed_bit k a,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Twin.mutually_exclusive p n]
      simp
    rw [trace_mul_cycle,← Matrix.mul_assoc (bit A a),← Matrix.mul_assoc (bit A a),
      Twin.mutually_exclusive p m]
    simp
  rw [Matrix.mul_assoc _ R,← (Twin.quiet_bit c d).eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (bit A a),Twin.mutually_exclusive p h]
  simp

theorem silent_cross (r : GroundRelation.density R) (p : IsStarProjection A)
    (u : U ∈ unitary (Operator I)) (c : Commute A R) (m : Repeat.disagree A U R=1) :
    cross (Twin.proposed A U true) (Twin.proposed A U false) R=0 := by
  have k := Twin.certainty r.1.nonneg p u (by rwa [Recall.mass,r.2,Complex.one_re])
  change cross (Twin.record A A U) (Twin.record A A 1) R=0
  rw [Twin.no_insert p]
  ext ⟨a,b⟩ ⟨d,e⟩ : 1
  rw [cross,of_apply,Twin.sameBit,zero_apply]
  split
  · rw [show (bit A e)ᴴ=bit A e from (Twin.sharp_bit p e).isSelfAdjoint]
    exact switched p c k a b e
  simp

open Shifts

theorem mixed :
    cross (Twin.proposed question first true) (Twin.proposed question first false) mixture=0 :=
  silent_cross mix_density (symmetric_sharp _ _) first_allowed.1
    ((undisturbed (symmetric_sharp _ _)).mp mix_quiet) mix_sure

end ClockFlow.Interference
