import Formal.ClockInterveneFreshWriter

/-! A reversible preparation on neutral internal registers cannot force a restriction on its stationary outputs when every register can arrive correlated with the apparatus. -/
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
variable [Fintype I] {u : Table I}

def back (u : Table I) : Table I := fun i j => conj (u j i)

theorem inverse (f : Frame u) : Frame (back u) := by
  constructor <;> intro i j
  · simpa [back,mul_comm,diagOne,eq_comm] using f.cols j i
  · simpa [back,mul_comm,diagOne,eq_comm] using f.rows j i

def act (u : Table I) := run (A := A) (fun i j (_ : Unit) => u i j)

theorem act_entry (u : Table I) (R : Table (I × A)) (q w : I) (x y : A) :
    act u R (q,x) (w,y) = ∑ i, ∑ j, R (i,x) (j,y) * (u i q * conj (u j w)) := by
  simp only [act,entry,Fintype.sum_unique]

theorem unitary_rows (f : Frame u) : Isometry (fun i j (_ : Unit) => u i j) := by
  intro i j
  simp only [Fintype.sum_unique,f.rows]

theorem invert (f : Frame u) (R : Table (I × A)) : act (back u) (act u R) = R := by
  funext ⟨q,x⟩ ⟨w,y⟩
  simp only [act_entry,sum_mul,back,starRingEnd_self_apply]
  calc
    _ = ∑ i, ∑ j, R (i,x) (j,y) *
        ((∑ a, u i a * conj (u q a)) * (∑ b, u w b * conj (u j b))) := by
      simp only [Fintype.sum_mul_sum]
      simp only [mul_sum]
      have reorder (g : I → I → I → I → ℂ) :
          ∑ a, ∑ b, ∑ i, ∑ j, g a b i j = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j := by
        simpa only [Fintype.sum_prod_type] using
          (sum_comm (s := (univ : Finset (I × I))) (t := (univ : Finset (I × I)))
            (f := fun z w => g z.1 z.2 w.1 w.2))
      rw [reorder]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun b _ => by ring
    _ = _ := by simp [f.rows,diagOne,mul_ite]

theorem onto_fixed [Fintype A] (f : Frame u) {R : Table (I × A)} {L : A → ℝ}
    (s : State R) (h : Invariant (fun z => L z.2) R) :
    ∃ S, State S ∧ Invariant (fun z => L z.2) S ∧ act u S = R := by
  refine ⟨act (back u) R,state s (unitary_rows (inverse f)),stationary h _,?_⟩
  simpa only [show back (back u) = u by funext i j; simp [back]] using invert (inverse f) R
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
