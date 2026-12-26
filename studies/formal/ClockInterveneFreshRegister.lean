import Formal.ClockInterveneFreshReverse

/-! A neutral unitary preparation acting on the memories and switches. The strongly correlated case permits arbitrary stationary preimages. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype I] [Fintype J]

def circuit (U : Table (I × J)) (R : Table (I × J × A)) : Table (I × J × A) :=
  port (Equiv.prodAssoc I J A).symm (act U (port (Equiv.prodAssoc I J A) R))

theorem matrix (U : Table (I × J)) (R : Table (I × J × A)) (k l : I) (q w : J) (x y : A) :
    circuit U R (k,q,x) (l,w,y) =
      ∑ b, ∑ i, ∑ c, ∑ j, R (b,i,x) (c,j,y) * (U (b,i) (k,q) * conj (U (c,j) (l,w))) := by
  simp only [circuit,port,Equiv.prodAssoc_symm_apply,act_entry,Fintype.sum_prod_type,
    Equiv.prodAssoc_apply]

theorem fixed_register {L : A → ℝ} {R : Table (I × J × A)}
    (s : Invariant (fun z => L z.2.2) R) (U : Table (I × J)) :
    Invariant (fun z => L z.2.2) (circuit U R) := by
  have w : Invariant (fun z => L z.2) (port (Equiv.prodAssoc I J A) R) :=
    fun x y e => s (x.1.1,x.1.2,x.2) (y.1.1,y.1.2,y.2) e
  exact fun x y e => stationary w (fun i j _ => U i j)
    ((x.1,x.2.1),x.2.2) ((y.1,y.2.1),y.2.2) e (D := Unit)

theorem register_state [Fintype A] {U : Table (I × J)} (f : Frame U)
    {R : Table (I × J × A)} (a : State R) : State (circuit U R) :=
  Filter.relabel_state _ (state (Filter.relabel_state _ a) (unitary_rows f))

theorem register_onto [Fintype A] {U : Table (I × J)} (f : Frame U)
    {R : Table (I × J × A)} {L : A → ℝ} (a : State R)
    (s : Invariant (fun z => L z.2.2) R) :
    ∃ S, State S ∧ Invariant (fun z => L z.2.2) S ∧ circuit U S = R := by
  refine ⟨circuit (back U) R,register_state (inverse f) a,fixed_register s _,?_⟩
  have e : port (Equiv.prodAssoc I J A) (circuit (back U) R) =
      act (back U) (port (Equiv.prodAssoc I J A) R) := rfl
  rw [circuit,e]
  have g := invert (inverse f) (port (Equiv.prodAssoc I J A) R)
  rw [show back (back U) = U by funext i j; simp [back]] at g
  rw [g]
  rfl

def atPosition (b : I) := outer (fun i => diagOne i b)
def attach (b : I) (R : Table A) := tensor (atPosition b) R

theorem position_state (b : I) : State (atPosition b) := by
  apply outer_state
  simp [diagOne,apply_ite (starRingEnd ℂ)]

theorem attached [Fintype A] (b : I) {R : Table A} (s : State R) :
    State (attach b R) :=
  tensor_state (position_state b) s

theorem attached_entry (U : Table (I × J)) (R : Table (J × A)) (b k l : I)
    (q w : J) (x y : A) :
    circuit U (attach b R) (k,q,x) (l,w,y) =
      ∑ i, ∑ j, R (i,x) (j,y) * (U (b,i) (k,q) * conj (U (b,j) (l,w))) := by
  simp [matrix,attach,atPosition,tensor,withProgram,outer,diagOne,apply_ite (starRingEnd ℂ),
    ite_mul]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
