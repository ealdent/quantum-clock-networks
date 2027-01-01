import ClockFlow.SourceSignOrthogonal

/-! A fixed inverse on the output recovers the two subnormalized sources. Their sum alone is insufficient. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

open Order (stack)
abbrev World := Cell × Coherence.Slots

def read (s : Bool) (X : Operator Cell) := archive (answer s) X
def decode (s : Bool) (Y : Operator World) := (stack (answer s))ᴴ * Y * stack (answer s)

theorem own (s : Bool) (X : Operator Cell) : decode s (read s X)=X := by
  simp only [decode,read,archive,← Matrix.mul_assoc,Coherence.isometry (complete s),Matrix.one_mul]
  rw [Matrix.mul_assoc,Coherence.isometry (complete s),Matrix.mul_one]

theorem other {s t : Bool} (h : s≠t) (X : Operator Cell) :
    decode s (read t X)=0 := by
  simp only [decode,read,archive,← Matrix.mul_assoc,orthogonal h,Matrix.zero_mul]

def model (X Y : Operator Cell) := read true X+read false Y

theorem first_sign (X Y : Operator Cell) : decode true (model X Y)=X := by
  have k : decode true (model X Y)=decode true (read true X)+decode true (read false Y) := by
    rw [model,decode,Matrix.mul_add,Matrix.add_mul]; rfl
  rw [k,own,other (by decide : true≠false),add_zero]

theorem second_sign (X Y : Operator Cell) : decode false (model X Y)=Y := by
  have k : decode false (model X Y)=decode false (read true X)+decode false (read false Y) := by
    rw [model,decode,Matrix.mul_add,Matrix.add_mul]; rfl
  rw [k,other (by decide : false≠true),own,zero_add]

theorem injective (X Y X' Y' : Operator Cell) :
    model X Y=model X' Y' ↔ X=X' ∧ Y=Y' := by
  constructor
  · intro e
    have f := congrArg (decode true) e
    have s := congrArg (decode false) e
    rw [first_sign,first_sign] at f
    rw [second_sign,second_sign] at s
    exact ⟨f,s⟩
  rintro ⟨rfl,rfl⟩
  rfl

end ClockFlow.SourceSign
