import Formal.ClockArithmeticFamilies

/-!
The three primes are good for each factor separately. Different
factors can have coincident residues without affecting the argument.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S R : Type} [CommRing S] [CommRing R] [IsDomain S]
def Good (p : ℕ) := p = 7 ∨ p = 11 ∨ p = 19

variable {p : ℕ} [CharP R p] (g : Good p) (f : S →+* R)
include g in
theorem separated {i : Fin 6} {x y : S} (m : poly x i = 0) (n : poly y i = 0)
    (e : f x = f y) : x = y := by
  by_contra b
  have a := (mul_eq_zero.mp (show (x-y)*quotient x y i=0 by
    rw [divide,m,n,sub_self])).resolve_left (sub_ne_zero.mpr b)
  have j := congrArg f a
  rw [transport,e,map_zero] at j
  have l := congrArg f n
  rw [natural,map_zero] at l
  have h := (CharP.cast_eq_zero_iff R p (disc i)).mp (bezout l j)
  rcases g with rfl|rfl|rfl <;> fin_cases i <;> norm_num [disc] at h

include g in
theorem injective {n : ℕ} {i : Fin 6} {v : Fin n → S}
    (w : Function.Injective v) (r : ∀ j, poly (v j) i = 0) :
    Function.Injective (f ∘ v) :=
  fun j k t => w (separated g f (r j) (r k) t)

variable (σ : S →+* S) (h : ∀ x, f (σ x) = f x ^ p)
include g h in
theorem stationary {i : Fin 6} {x : S} (m : poly x i = 0)
    (k : ℕ) (r : ∀ y : R, poly y i = 0 → y^(p^k) = y) : step σ k x = x := by
  apply separated g f _ m
  · rw [reduce σ f h]
    exact r _ (by rw [← natural,m,map_zero])
  rw [← natural,m,map_zero]

end ClockNetwork.Arithmetic
