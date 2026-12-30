import ModularTime.RailShell

noncomputable section
namespace ModularTime.Transport
open Finset
variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

namespace Terminal
variable {D E : I → Module.End R V} {x : V} {q : ℕ → V →ₗ[R] R}
  {v : ℕ → V} {n : ℕ}
variable (h : Terminal D E x q v n)
include h

theorem first_change (a : I) :
    q 0 ((D a ^ (2*n+1)) x) - q 0 ((E a ^ (2*n+1)) x) =
     (∏ i ∈ range n, h.left.up a i)*h.change a*(∏ i ∈ range n, h.right.up a i) := by
  have t := h.central (List.replicate n a) (List.replicate n a)
    (List.length_replicate ..) (List.length_replicate ..) a
  rw [List.reverse_replicate,out_replicate,out_replicate,← List.replicate_succ',
      ← List.replicate_add,show n+1+n=2*n+1 by omega,product_replicate,product_replicate] at t
  exact t

theorem second_change (a : I) :
    q 0 ((D a ^ (2*n+2)) x) - q 0 ((E a ^ (2*n+2)) x) =
      (∏ i ∈ range n, h.left.up a i)*h.change a*(∏ i ∈ range n, h.right.up a i)*
        ((∑ i ∈ range (n+1), h.left.stay a i)+(∑ i ∈ range (n+1), h.right.stay a i)) := by
  let r := List.replicate n a
  have len : r.length=n := List.length_replicate ..
  have first : q 0 ((D a^n) (v n))=∏ i ∈ range n, h.left.up a i := by
    rw [← product_replicate,h.back r len]
    simp only [r,List.reverse_replicate,out_replicate]
  have second : q n ((E a^n) x)=∏ i ∈ range n, h.right.up a i := by
    rw [← product_replicate,h.front r len]
    exact out_replicate _ _ _
  have third : q 0 ((D a ^ n) (D a (v n))) =
       (∏ i ∈ range n, h.left.up a i)*(∑ i ∈ range (n+1), h.left.stay a i) := by
    rw [← Module.End.mul_apply,← pow_succ,← product_replicate,← pull,List.reverse_replicate,
      product_replicate]
    exact h.left.first_delay a n
  have middle (u : V) : (D a^2) u - (E a^2) u =
      (h.change a*q n u) • (D a (v n)) + (h.change a*q n (E a u)) • v n := by
    rw [← map_smul,← h.differs,← h.differs,map_sub,pow_two,pow_two,
      Module.End.mul_apply,Module.End.mul_apply]
    abel
  have t := h.core r (List.replicate 2 a) r len.le len.le
  simp only [r,← List.replicate_add,show n+2+n=2*n+2 by omega,product_replicate] at t
  rw [t,middle,map_add,map_smul,map_smul,map_add,map_smul,map_smul,third,first,second,
      ← Module.End.mul_apply,← pow_succ',h.right.first_delay,smul_eq_mul,smul_eq_mul]
  ring

end Terminal

end ModularTime.Transport

