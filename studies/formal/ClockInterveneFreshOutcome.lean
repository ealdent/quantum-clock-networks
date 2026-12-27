import Formal.ClockInterveneFreshRegister

/-! The record may start at any definite position. Each first outcome leaves a fresh pair of settings against the full outside state, including events of zero probability. -/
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
variable [NeZero m]

def written (b : Question m) (R : Table (Question m × A)) :=
  circuit (writer (joined m)) (attach b R)

def part (b : Question m) (R : Table (Question m × A)) (k : Question m) :=
  block (written b R) k

theorem part_entry (b : Question m) (R : Table (Question m × A))
    (k q w : Question m) (x y : A) :
    part b R k (q,x) (w,y) =
      ∑ i, ∑ j, R (i,x) (j,y) * (pair m i q (k-b) * conj (pair m j w (k-b))) := by
  simp only [part,block,written,attached_entry,writer,joint_pair]

theorem same (b : Question m) (R : Table (Question m × A)) (k q w : Question m) (x y : A) :
    part b R k (q,x) (q,y) = part b R k (w,x) (w,y) := by
  have h := (basis_iff (joint_basis m)).mp ((joint_pair m).symm ▸ settles m)
  rw [part_entry,part_entry]
  simp only [← joint_pair,label,h (k-b)]

/-- This is a subnormalized state. There is no division by the probability
of the first reading. The record can be kept in the analysis. -/
theorem per_outcome (b : Question m) (R : Table (Question m × A)) (k : Question m) :
    Fresh (part b R k) (right (part b R k)) := by
  intro q x y
  simp only [block,right,same b R k _ q x y,sum_const,card_univ,nsmul_eq_mul,portion,
    ofReal_inv,ofReal_natCast,← mul_assoc,inv_mul_cancel₀ card_posC,one_mul]

theorem forget (b : Question m) (R : Table (Question m × A)) :
    ∑ k, part b R k = run (pair m) R := by
  funext ⟨q,x⟩ ⟨w,y⟩
  simp only [sum_apply,part_entry,entry]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  exact congrArg _ ((Equiv.subRight b).sum_comp (fun d => pair m i q d * conj (pair m j w d)))

theorem untouched_state [Fintype A] (b : Question m) {R : Table (Question m × A)}
    (s : State R) : State (written b R) :=
  register_state (reversible (joint_basis _)) (attached _ s)

theorem untouched_energy (b : Question m) {R : Table (Question m × A)} {L : A → ℝ}
    (s : Invariant (ignoreLabel L) R) :
    Invariant (fun z => L z.2.2) (written b R) := by
  apply fixed_register
  intro x y n
  simp only [attach,tensor,withProgram,s x.2 y.2 n,mul_zero]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
