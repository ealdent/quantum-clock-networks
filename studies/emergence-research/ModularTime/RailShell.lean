import ModularTime.RailReturn

noncomputable section
namespace ModularTime.Transport
open Finset
variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

namespace Terminal
variable {D E : I → Module.End R V} {x : V} {q : ℕ → V →ₗ[R] R}
  {v : ℕ → V} {n : ℕ}
variable (h : Terminal D E x q v n)
include h

theorem right_eq (l : List I) (len : l.length ≤ n) : product D l x = product E l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at len
    rw [product,product,Module.End.mul_apply,Module.End.mul_apply,ih (by omega)]
    apply sub_eq_zero.mp
    rw [h.differs,h.right.light l n len,mul_zero,zero_smul]

theorem left_eq (l : List I) (len : l.length ≤ n) (u : V) :
    q 0 (product D l u)=q 0 (product E l u) := by
  induction l using List.reverseRecOn generalizing u with
  | nil => rfl
  | append_singleton l i ih =>
    simp only [List.length_append,List.length_singleton] at len
    rw [product_append,product_append,Module.End.mul_apply,Module.End.mul_apply,
      product,product,product,product,mul_one,mul_one,← ih (by omega)]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,h.differs,map_smul,map_smul,h.before l len,smul_zero]

/-- With sites numbered 0 through n, changing only the final diagonal
leaves all endpoint words through 2n factors fixed. -/
theorem quiet (l : List I) (len : l.length ≤ 2*n) :
    q 0 (product D l x)=q 0 (product E l x) := by
  conv_lhs => rw [← List.take_append_drop n l,product_append,Module.End.mul_apply]
  conv_rhs => rw [← List.take_append_drop n l,product_append,Module.End.mul_apply]
  rw [h.left_eq _ (by simp),h.right_eq _ (by simp; omega)]

theorem core (l m r : List I) (hl : l.length ≤ n) (hr : r.length ≤ n) :
    q 0 (product D (l++m++r) x) - q 0 (product E (l++m++r) x) =
      q 0 (product D l (product D m (product E r x) - product E m (product E r x))) := by
  rw [product_append,product_append,product_append,product_append,
    Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,
    h.right_eq _ hr,← h.left_eq _ hl,map_sub,map_sub]

theorem central (l r : List I) (hl : l.length=n) (hr : r.length=n) (a : I) :
    q 0 (product D (l++[a]++r) x) - q 0 (product E (l++[a]++r) x) =
         out h.left.up l.reverse * h.change a * out h.right.up r := by
  rw [h.core l [a] r hl.le hr.le,product,product,product,product,mul_one,mul_one,
    h.differs,map_smul,map_smul,h.back l hl,h.front r hr,smul_eq_mul]
  ring

end Terminal

end ModularTime.Transport

