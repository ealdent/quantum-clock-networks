import Std
/-!
Algebra of the compressed response construction in C6–C7. Input assumptions
include the stationary multiplier equations. The real part and imaginary part
of the scalar energy obey the same identities. Finite-dimensional minimization,
Hilbert-space compression and spectral statements are proved in the text.
-/

open Lean.Grind Std
namespace QuantumSlots
variable {R : Type} [CommRing R]

/-- Physical swap takes the two policy factors at a slot to the
correct factors of its reverse. -/
theorem flip_factors {A X : Type} (v : A → X → R) (a b : A) (j k : X) :
    v b j * v a k = v a k * v b j := by grind

/-- One directed row in the transformed form. -/
theorem row_equation (x y bar r f g h : R)
    (slot : x*r = y + bar) :
    x*(r*f) - y*g - bar*h = y*(f-g) + bar*(f-h) := by grind

/-- Sum the two oriented residuals for one symmetric edge. -/
theorem edge_form (w r s f g : R) :
    r*f*(w*s*(f-g)) + s*g*(w*r*(g-f)) = w*r*s*(f-g)*(f-g) := by grind

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem square_nonnegative (u : F) : 0 ≤ u*u := by
  by_cases pos : 0 ≤ u
  · exact OrderedRing.mul_nonneg pos pos
  · have n : 0 ≤ -u := by grind
    have g := OrderedRing.mul_nonneg n n
    grind

theorem edge_zero {w r s f g : F} (hw : 0 < w) (hr : 0 < r) (hs : 0 < s)
    (eq : w*r*s*(f-g)*(f-g) = 0) : f = g := by
  have x := OrderedRing.mul_pos (OrderedRing.mul_pos hw hr) hs
  have p := Field.of_mul_eq_zero eq
  rcases p with pp|pp
  · have q := Field.of_mul_eq_zero pp
    grind
  · grind

theorem zero_propagates {A : Type} (edge : A → A → Prop)
    (connected : ∀ S : A → Prop, (∃ x, S x) →
      (∀ a b, edge a b → S a → S b) → ∀ x, S x)
    (w : A → A → F) (r f : A → F)
    (pos : ∀ a b, edge a b → 0 < w a b) (hr : ∀ x, 0 < r x)
    (zeros : ∀ a b, edge a b →
      w a b*r a*r b*(f a-f b)*(f a-f b) = 0) (x y : A) : f y = f x := by
  apply connected (fun a => f a = f x) ⟨x,rfl⟩ _ y
  intro a b hab eq
  have e := edge_zero (pos a b hab) (hr a) (hr b) (zeros a b hab)
  exact e.symm.trans eq

theorem two_slots {d e m n k x y : F}
    (hx : k ≤ m) (hy : k ≤ n)
    (principal : 0 ≤ (d-m)*x*x + (e-n)*y*y - 2*x*y) :
    k*(x*x+y*y) ≤ d*x*x + e*y*y - 2*x*y := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left hx (square_nonnegative x)
  have b := OrderedRing.mul_le_mul_of_nonneg_left hy (square_nonnegative y)
  grind

/-- The bound p_b ≤ L r_ba uses d = 2+D_b, s the row sum and z an
upper bound on the combined row and column sums. -/
theorem slot_lower {p s d z M x : F}
    (np : p ≤ s*s) (cap : d*s ≤ z) (pos : 0 ≤ s)
    (deg : 0 ≤ M) (nn : 0 ≤ x) (row : s ≤ M*d*x) : p ≤ M*z*x := by
  have t := OrderedRing.mul_le_mul_of_nonneg_left row pos
  have b := OrderedRing.mul_le_mul_of_nonneg_left cap (OrderedRing.mul_nonneg deg nn)
  grind

theorem outer_step {d x y L p : F}
    (pos : 0 < d) (np : 0 ≤ p)
    (cap : d*y ≤ 2) (compare : p ≤ L*(d*x)) : p*y ≤ 2*L*x := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left cap np
  by_cases h : 2*L*x < p*y
  · have c := OrderedRing.mul_pos pos (show 0 < p*y - 2*L*x by grind)
    grind
  · grind

theorem three_steps (a b c : F) :
    (a+b+c)*(a+b+c) ≤ 3*(a*a+b*b+c*c) := by
  have u := square_nonnegative (a-b)
  have v := square_nonnegative (a-c)
  have w := square_nonnegative (b-c)
  grind

theorem energy_budget {same outer middle V Qs Qr L M K : F}
    (ns : 0 ≤ Qs) (nr : 0 ≤ Qr)
    (inside : same ≤ M*Qs)
    (across : V ≤ same + 3*(outer+middle))
    (edges : middle ≤ L*L*Qr)
    (shared : outer ≤ 4*L*M*Qs)
    (cs : M+12*L*M ≤ K) (cr : 3*L*L ≤ K) :
    V ≤ K*(Qs+Qr) := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left cs ns
  have b := OrderedRing.mul_le_mul_of_nonneg_left cr nr
  grind

#print axioms flip_factors
#print axioms row_equation
#print axioms edge_form
#print axioms square_nonnegative
#print axioms edge_zero
#print axioms zero_propagates
#print axioms two_slots
#print axioms slot_lower
#print axioms outer_step
#print axioms three_steps
#print axioms energy_budget
end QuantumSlots
