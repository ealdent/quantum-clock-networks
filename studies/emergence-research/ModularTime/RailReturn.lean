import ModularTime.RailArrival

noncomputable section
namespace ModularTime.Transport
open Finset
variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def dual (A : Module.End R V) : Module.End R (V →ₗ[R] R) where
  toFun f := f.comp A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atVector (v : V) : (V →ₗ[R] R) →ₗ[R] R where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem product_append (D : I → Module.End R V) (l r : List I) :
    product D (l++r)=product D l*product D r := by
  induction l with
  | nil => simp [product]
  | cons a l ih => rw [List.cons_append,product,ih,product,mul_assoc]

theorem product_replicate (D : I → Module.End R V) (a : I) (n : ℕ) :
    product D (List.replicate n a)=D a^n := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [List.replicate_succ,product,ih,pow_succ']

theorem out_replicate (f : I → ℕ → R) (a : I) (n : ℕ) :
    out f (List.replicate n a)=∏ i ∈ range n, f a i := by
  induction n with
  | zero => simp [out]
  | succ n ih => rw [List.replicate_succ,out,List.length_replicate,ih,prod_range_succ,mul_comm]

theorem pull (D : I → Module.End R V) (f : V →ₗ[R] R) (v : V) (l : List I) :
    atVector v (product (fun i => dual (D i)) l.reverse f) = f (product D l v) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,product_append,Module.End.mul_apply,product,product,product,ih]
    rfl

structure Terminal (D E : I → Module.End R V) (x : V)
    (q : ℕ → V →ₗ[R] R) (v : ℕ → V) (n : ℕ) where
  left : Row (fun i => dual (D i)) (q 0) (fun i => atVector (v i))
  right : Row E x q
  change : I → R
  differs : ∀ a y, D a y - E a y = (change a*q n y) • v n

namespace Terminal
variable {D E : I → Module.End R V} {x : V} {q : ℕ → V →ₗ[R] R}
  {v : ℕ → V} {n : ℕ}
variable (h : Terminal D E x q v n)
include h

theorem before (l : List I) (small : l.length < n) :
    q 0 (product D l (v n))=0 := by
  rw [← pull]
  exact h.left.light _ _ (by simpa)

theorem back (l : List I) (len : l.length=n) :
    q 0 (product D l (v n))=out h.left.up l.reverse := by
  have b := h.left.arrival l.reverse
  rw [List.length_reverse,len] at b
  rw [← pull]
  exact b

theorem front (l : List I) (len : l.length=n) :
    q n (product E l x)=out h.right.up l := by
  have b := h.right.arrival l
  rw [len] at b
  exact b

end Terminal

end ModularTime.Transport

