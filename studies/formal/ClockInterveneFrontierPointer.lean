import Formal.ClockInterveneFrontierOptimal
import Formal.ClockInterveneFreshReverse

/-! A projective measurement with any finite outcome type can be written coherently into a neutral pointer. Each branch controls its own permutation of the pointer positions. -/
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

def Sharp (D : Detector X Y) := ∀ r s i j, ∑ z, D.E r i z * D.E s z j =
  if r = s then D.E r i j else 0

/-- Row indexes are the input, column indexes are the output. -/
def write (D : Detector X Y) (p : Y → Equiv.Perm Y) : Table (X × Y) :=
  fun i j => ∑ r, if p r i.2 = j.2 then D.E r j.1 i.1 else 0

variable (D : Detector X Y) (p : Y → Equiv.Perm Y)

omit [Fintype X] in
theorem blank {b : Y} (h : ∀ r, p r b = r) (x y : X) (r : Y) :
    write D p (x,b) (y,r) = D.E r y x := by simp [write,h]

omit [Fintype X] in
theorem neutral {G : X → ℝ} (c : Bridge.conserving G D) :
    Invariant (fun i => G i.1) (write D p) := by
  intro x y t
  exact sum_eq_zero fun r _ => by simp [c r y.1 x.1 (Ne.symm t)]

omit [Fintype X] in
theorem hermitian (h : ∀ r t, p r (p r t) = t) (x y : X × Y) :
    conj (write D p x y) = write D p y x := by
  simp only [write,map_sum]
  refine sum_congr rfl fun r _ => ?_
  have v : p r x.2 = y.2 ↔ p r y.2 = x.2 := by
    constructor <;> intro e <;> rw [← e,h]
  by_cases w : p r x.2 = y.2
  · simpa [w,v.mp w] using (entry_symm (D.pos r) x.1 y.1).symm
  simp [w,mt v.mpr w]

theorem contract (s : Sharp D) (u : X × Y) (c t : Y) (y : X) :
    ∑ z, write D p u (z,c) * D.E t y z =
      if p t u.2 = c then D.E t y u.1 else 0 := by
  simp only [write,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [mul_comm (D.E _ _ u.1)]
  rw [sum_eq_single t]
  · simp [s t t]
  · intro b _ e
    simp [s t b,Ne.symm e]
  simp

theorem squared (s : Sharp D) (h : ∀ r t, p r (p r t) = t) (x y : X × Y) :
    ∑ z, write D p x z * write D p z y = diagOne x y := by
  rw [Fintype.sum_prod_type,sum_comm]
  have a (z : X) (c : Y) : write D p (z,c) y =
      ∑ t, if p t c = y.2 then D.E t y.1 z else 0 := rfl
  simp only [a,mul_sum,mul_ite,mul_zero]
  have v (c : Y) :
      (∑ z, ∑ t, if p t c = y.2 then write D p x (z,c) * D.E t y.1 z else 0) =
        ∑ t, if p t c = y.2 then (if p t x.2 = c then D.E t y.1 x.1 else 0) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    split
    · simpa [*] using contract D p s x c t y.1
    simp [*]
  simp only [v]
  rw [sum_comm]
  have b (t : Y) :
      (∑ c, if p t c = y.2 then (if p t x.2 = c then D.E t y.1 x.1 else 0) else 0) =
        if x.2 = y.2 then D.E t y.1 x.1 else 0 := by
    rw [sum_eq_single (p t x.2)]
    · simp [h]
    · intro j _ e
      simp [Ne.symm e]
    simp
  simp only [b]
  by_cases t : x.2 = y.2
  · simp [t,Bridge.complete,diagOne,Prod.ext_iff,eq_comm]
  simp [t,diagOne,Prod.ext_iff]

theorem unitary (s : Sharp D) (h : ∀ r t, p r (p r t) = t) :
    Renew.Frame (write D p) := by
  constructor <;> intro x y
  · simp only [hermitian D p h,squared D p s h]
  simp only [hermitian D p h,mul_comm (write _ _ _ x),squared D p s h]
  simp [diagOne,eq_comm]

theorem erase (s : Sharp D) (h : ∀ r t, p r (p r t) = t) (R : Table ((X × Y) × I)) :
    Renew.act (write D p) (Renew.act (write D p) R) = R := by
  have e : Renew.back (write D p) = write D p := funext fun x =>
    funext fun y => hermitian D p h y x
  simpa only [e] using Renew.invert (unitary D p s h) R
end Pointer
end Frontier

end ClockNetwork.Intervene.Visibility
