import Formal.ClockInterveneFrontierPointer

/-! Inspect only a final pointer. The entire unnormalized conditional density matrix on a spectator agrees with the intended projective measurement, including zero-probability outcomes. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
namespace Pointer
variable [Fintype X] [Fintype Y]
variable {b : Y} (D : Detector X Y) (p : Y → Equiv.Perm Y)

def start (b : Y) (R : Table (X × I)) : Table ((X × Y) × I) :=
  fun i j => if i.1.2 = b then (if j.1.2 = b then R (i.1.1,i.2) (j.1.1,j.2) else 0) else 0

omit [Fintype Y] [Fintype X] in
theorem prep {H : X × I → ℝ} {R : Table (X × I)} (u : Invariant H R) (b : Y) :
    Invariant (fun i => H (i.1.1,i.2)) (start b R) := by
  intro i j h
  simp [start,u _ _ h]

theorem ready [Fintype I] {R : Table (X × I)} (u : State R) (b : Y) :
    State (start b R) := by
  constructor
  · have v := u.one
    simp only [total,Fintype.sum_prod_type] at v ⊢
    simpa [start,sum_ite_irrel] using v
  obtain ⟨L,t,f,e⟩ := u.gram
  refine ⟨L,t,fun i l => if i.1.2 = b then f (i.1.1,i.2) l else 0,?_⟩
  intro i j
  by_cases g : i.1.2 = b <;> by_cases h : j.1.2 = b <;> simp [start,g,h,e]

def finish (b : Y) (R : Table (X × I)) :=
  Renew.act (write D p) (start b R)

theorem valid_finish [Fintype I] (s : Sharp D) (h : ∀ r t, p r (p r t) = t)
    {R : Table (X × I)} (v : State R) :
    State (finish D p b R) := by
  unfold finish Renew.act
  exact Renew.state (V := fun i j (_ : Unit) => write D p i j)
    (ready v b) (Renew.unitary_rows (unitary D p s h))

theorem finished (w : ∀ t, p t b = t) (R : Table (X × I)) (x y : X) (r t : Y) (i j : I) :
    finish D p b R ((x,r),i) ((y,t),j) =
      ∑ a, ∑ c, R (a,i) (c,j) * (D.E r x a * D.E t c y) := by
  rw [finish,Renew.act_entry]
  simp only [Fintype.sum_prod_type,start,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero]
  simp only [sum_ite_eq',mem_univ,if_true,blank D p w]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [← entry_symm (D.pos t) c y]

def pointer (R : Table ((X × Y) × I)) (r : Y) (i j : I) :=
  ∑ x, R ((x,r),i) ((x,r),j)

theorem branch (s : Sharp D) (w : ∀ t, p t b = t) (R : Table (X × I)) (r : Y) (i j : I) :
    pointer (finish D p b R) r i j = ∑ a, ∑ c, R (a,i) (c,j) * D.E r c a := by
  simp only [pointer,finished D p w]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp [← mul_sum,mul_comm (D.E r _ a),s r r]

theorem records [Fintype I] (s : Sharp D) (w : ∀ t, p t b = t)
    (R : Table (X × I)) (r : Y) :
    (total (pointer (finish D p b R) r)).re = D.output (left R) r := by
  simp only [Detector.output,total,branch D p s w,left,weight,sum_mul]
  rw [sum_comm]
  exact congrArg Complex.re (sum_congr rfl fun _ _ => sum_comm)
end Pointer
end Frontier

end ClockNetwork.Intervene.Visibility
