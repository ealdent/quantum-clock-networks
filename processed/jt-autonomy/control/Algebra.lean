import Mathlib.Algebra.Ring.Basic

/- Words in the proposed internal operations. No index represents
   an instant. Generators include the adjoints of the primitive effects. -/
namespace Reading
variable {A : Type*} [Ring A]

inductive Word (S : A → Prop) : A → Prop where
  | primitive {x} (hx : S x) : Word S x
  | unit : Word S 1
  | sum {x y} : Word S x → Word S y → Word S (x+y)
  | product {x y} : Word S x → Word S y → Word S (x*y)
  | negative {x} : Word S x → Word S (-x)

theorem preserved {S : A → Prop} (p : A)
    (loc : ∀ x, S x → p*x = x*p) {x : A} (h : Word S x) :
    p*x = x*p := by
  induction h with
  | primitive t => exact loc _ t
  | unit => simp
  | sum _ _ h k => rw [mul_add, add_mul, h, k]
  | product _ _ h k => rw [← mul_assoc, h, mul_assoc, k, mul_assoc]
  | negative _ h => rw [mul_neg, h, neg_mul]

/-- Every joint record event in the generated algebra is fixed by
    unread geometric pinching, regardless of the state. -/
theorem invisible {S : A → Prop} (p : A) (hp : p*p=p)
    (loc : ∀ x, S x → p*x = x*p) {x : A} (h : Word S x) :
    p*x*p+(1-p)*x*(1-p)=x := by
  have a : p*x*p=x*p := by rw [preserved p loc h, mul_assoc,hp]
  rw [a, sub_mul, one_mul, sub_mul, mul_sub x, mul_one, mul_sub (p*x), mul_one, a]
  simp [preserved p loc h]

/-- The same conclusion holds for two general scalar multipliers.
    The pair of left factors represents their adjoints. -/
theorem instrument {S : A → Prop} (a b c d : A) (norm : a*b+c*d=1)
    (ha : ∀ x, S x → a*x=x*a) (hc : ∀ x, S x → c*x=x*c)
    {x : A} (h : Word S x) :
    a*x*b+c*x*d = x := by
  rw [preserved a ha h, preserved c hc h, mul_assoc, mul_assoc x c,
      ← mul_add, norm, mul_one]

#print axioms preserved
#print axioms invisible
#print axioms instrument
end Reading
