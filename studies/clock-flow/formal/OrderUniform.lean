import ClockFlow.OrderResident

/-! All four possibilities for the two orders with the very same
unconditioned four-outcome distribution. Only diagonal operators are needed. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
open Answer
variable {X Y R H : Operator I}

open Snapshot

abbrev Two := Bool × Bool

def relabel (x t a : Bool) := if x && t then !a else a

theorem relabel_twice (x t a : Bool) : relabel x t (relabel x t a)=a := by
  unfold relabel
  split <;> simp

def address (x y s t : Bool) : Equiv.Perm Two where
  toFun p := (relabel x t p.1,relabel y s p.2)
  invFun p := (relabel x t p.1,relabel y s p.2)
  left_inv p := by simp [relabel_twice]
  right_inv p := by simp [relabel_twice]

def bits (x y s t a b : Bool) := readout (address x y s t (a,b))

theorem bits_full (x y : Bool) : full (bits x y) := by
  intro s t
  exact (Equiv.sum_comp (address x y s t) (fun i => (readout i)ᴴ*readout i)).trans
    (readout_total Two)

theorem bits_conserve (x y : Bool) (e : D → Two → ℂ) :
    conserving (fun i => diagonal (e i)) (bits x y) := by
  intro s t a b i
  rw [Commute,SemiconjBy,bits,readout,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

theorem bits_unseen (x y s t a b : Bool) :
    chance ((bits x y s t a b)ᴴ*bits x y s t a b) 1=1/4 := by
  rw [chance,Answer.witness,bits,readout_adj,readout_square,Answer.dot,Matrix.one_mul]
  norm_num [Two,readout,trace,Fintype.card_prod]

theorem bits_swapped (x y s t a b : Bool) :
    swapped (bits x y) t s b a=readout (relabel x t a,relabel y s b) := rfl

end ClockFlow.Order
