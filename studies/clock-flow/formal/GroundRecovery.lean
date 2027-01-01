import ClockFlow.GroundBit

/-! The reduced data channel is unchanged even when the
neutral qubit is initially correlated with the data. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I L : Type*}

def blockAt (b : Bool) (M : Obs (Bool × I)) : Obs I :=
  Matrix.of fun i j => M (b,i) (b,j)

def discardBit (M : Obs (Bool × I)) : Obs I :=
  blockAt true M + blockAt false M

variable [Fintype I]

theorem bit_row (K : L → Obs I) (l : L) (M : Obs (Bool × I)) (b r : Bool) (i j : I) :
    (lifted K (b,l) * M * (lifted K (b,l))ᴴ) (r,i) (r,j) =
      if r=(!b) then (K l * blockAt b M * (K l)ᴴ) i j else 0 := by
  cases b <;> cases r <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,lifted,blockAt]

variable [Fintype L]

theorem bit_channel (K : L → Obs I) (M : Obs (Bool × I)) :
    discardBit (∑ p, lifted K p * M * (lifted K p)ᴴ) =
      ∑ l, K l * discardBit M * (K l)ᴴ := by
  ext i j : 1
  simp only [discardBit,add_apply,blockAt,of_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,Fintype.sum_bool,bit_row,Matrix.mul_add,Matrix.add_mul]
  simp [Finset.sum_add_distrib,add_comm]

variable [Nonempty I] [DecidableEq I] [DecidableEq L] {K : L → Obs I}

theorem recover_all (h : Complete K) {v : Option (Bool × L) → ℂ}
    (m : Maximum (code (lifted K)) v) (M : Obs (Bool × I)) :
    discardBit (decode (code (lifted K)) v M) =
      ∑ l, K l * discardBit M * (K l)ᴴ := by
  rw [decode_all (lifted_complete h) (marked K) (many h) m,bit_channel]

end ClockFlow.GroundRelation
