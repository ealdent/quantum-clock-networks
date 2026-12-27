import Std

/-!
The algebra of Appendix A. Noncommutative operator identities hold in any
unital ring. Metric estimates use a nonnegative submultiplicative norm with
triangle inequality and the stated equality of adjoint norms. The statements
do not formalize channel dilation, spectral calculus or matrix positivity.
-/

open Lean.Grind Std
namespace LocalSupport

section Operators
variable {R : Type} [Ring R] {P U W : R}

/-- W is the inverse of the logical unitary U. -/
theorem unitary_test (wu : W * U = 1) (uw : U * W = 1) (Y : R) :
    W * Y * U = Y ↔ U * Y = Y * U := by
  constructor
  · intro h
    calc
      U * Y = U * (W * Y * U) := congrArg (fun t => U*t) h.symm
      _ = (U*W)*Y*U := by grind
      _ = Y*U := by rw [uw,Semiring.one_mul]
  · intro h
    calc
      W*Y*U = W*(Y*U) := by grind
      _ = W*(U*Y) := by rw [h]
      _ = (W*U)*Y := by grind
      _ = Y := by rw [wu,Semiring.one_mul]

def block (P A : R) := P*A*P
def off (P A : R) := (1-P)*A*P
def back (P A : R) := P*A*(1-P)
def bracket (A B : R) := A*B-B*A

theorem block_product (hp : P*P=P) (A B : R) :
    block P A * block P B = block P (A*B) - back P A * off P B := by
  unfold block back off
  calc
    P*A*P*(P*B*P) = P*A*(P*P)*B*P := by grind
    _ = P*A*P*B*P := by rw [hp]
    _ = P*(A*B)*P-P*A*(1-P)*((1-P)*B*P) := by
      have hq : (1-P)*(1-P)=1-P := by
        calc
          (1-P)*(1-P) = 1-P-P+P*P := by grind
          _ = 1-P := by rw [hp]; grind
      calc
        P*A*P*B*P = P*(A*B)*P-P*A*(1-P)*B*P := by grind
        _ = P*(A*B)*P-P*A*((1-P)*(1-P))*B*P := by rw [hq]
        _ = _ := by grind

theorem commutator (hp : P*P=P) (A B : R) :
    bracket (block P A) (block P B) =
      block P (bracket A B) + (back P B * off P A - back P A * off P B) := by
  unfold bracket
  rw [block_product hp, block_product hp]
  unfold block
  grind

theorem disjoint (hp : P*P=P) {A B : R} (comm : A*B=B*A) :
    bracket (block P A) (block P B) =
      back P B * off P A - back P A * off P B := by
  rw [commutator hp]
  unfold block bracket
  rw [comm]
  grind

theorem preserves (hp : P*P=P) {A B : R} (comm : A*B=B*A)
    (right : off P B=0) (left : back P B=0) :
    bracket (block P A) (block P B) = 0 := by
  rw [disjoint hp comm, right, left, Semiring.zero_mul, Semiring.mul_zero]
  grind

/-- For a Hermitian projection B, back P B is the adjoint of off P B. -/
theorem projection_defect (hp : P*P=P) {B : R} (hb : B*B=B) :
    back P B * off P B = block P B - block P B * block P B := by
  have h := block_product hp B B
  rw [hb] at h
  grind

theorem sharp_barrier (hp : P*P=P) {A B : R} (comm : A*B=B*A)
    (hb : B*B=B) (sharp : block P B*block P B=block P B)
    (definite : back P B * off P B = 0 → off P B = 0 ∧ back P B = 0) :
    bracket (block P A) (block P B) = 0 := by
  have h : back P B * off P B = 0 := by
    rw [projection_defect hp hb, sharp]
    grind
  exact preserves hp comm (definite h).1 (definite h).2

end Operators

section Estimates
variable {R F : Type} [Ring R] [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

structure Gauge (N : R → F) : Prop where
  sub : ∀ a b, N (a-b) ≤ N a + N b
  mul : ∀ a b, N (a*b) ≤ N a * N b

theorem leakage {N : R → F} (g : Gauge N) {P A B : R} (hp : P*P=P)
    (comm : A*B=B*A) (aa : N (back P A) = N (off P A))
    (bb : N (back P B) = N (off P B)) :
    N (bracket (block P A) (block P B)) ≤ 2 * N (off P A) * N (off P B) := by
  rw [disjoint hp comm]
  have t := g.sub (back P B * off P A) (back P A * off P B)
  have u := g.mul (back P B) (off P A)
  have v := g.mul (back P A) (off P B)
  rw [bb] at u
  rw [aa] at v
  grind

theorem remote_odds {p e old success failure : F}
    (hp : 0 ≤ p) (hf : 0 ≤ failure) (ho : old ≤ e)
    (hs : 1-e ≤ success) (localMass : old = p*success + failure) :
    p*(1-e) ≤ e := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hs hp
  grind

theorem exact_barrier {p old success failure : F}
    (hf : 0 ≤ failure) (ho : old = 0) (hs : success = 1)
    (hp : 0 ≤ p) (localMass : old = p*success + failure) :
    p = 0 := by
  have h := remote_odds (e:=0) hp hf (by grind) (by grind) localMass
  grind

theorem restored_failure {p old success : F} (hp : p ≠ 0)
    (localMass : old = p*success + (1-p)*old) : success = old := by
  have h : p*(success-old) = 0 := by grind
  rcases Field.of_mul_eq_zero h with hz|hz
  · exact False.elim (hp hz)
  · grind

end Estimates

#print axioms unitary_test
#print axioms block_product
#print axioms commutator
#print axioms disjoint
#print axioms preserves
#print axioms projection_defect
#print axioms sharp_barrier
#print axioms leakage
#print axioms remote_odds
#print axioms exact_barrier
#print axioms restored_failure
end LocalSupport
