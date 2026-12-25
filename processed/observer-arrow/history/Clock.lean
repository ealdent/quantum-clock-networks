import Mathlib.Tactic.Abel
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ClockAlgebra
variable {A : Type} [Ring A]

theorem flip (U V : A) (sign : U*U=1) (anti : U*V = -(V*U)) :
    U*V*U = -V := by rw [anti, neg_mul, mul_assoc, sign, mul_one]

theorem keep (U V : A) (sign : U*U=1) (comm : U*V=V*U) :
    U*V*U = V := by rw [comm, mul_assoc, sign, mul_one]

/-- U is the clock sign. V contains all terms preserved by it, while
    T is the transverse energy term. -/
theorem energyDiff (U V T : A) (sign : U*U=1) (comm : U*V=V*U)
    (anti : U*T = -(T*U)) :
    U*(V-T)*U - (V-T) = T+T := by
  rw [mul_sub, sub_mul, keep U V sign comm, flip U T sign anti]
  abel

/-- Bare energy V-T, with T anticommuting with the tested clock sign Z. -/
theorem oscillator (V T Z : A) (comm : V*T=T*V) (cz : V*Z=Z*V)
    (anti : Z*T = -(T*Z)) :
    let K := V-T
    let B := K*Z-Z*K
    K*B-B*K = (T*T)*Z + (T*T)*Z + (T*T)*Z + (T*T)*Z := by
  dsimp
  have h : (V-T)*Z-Z*(V-T) = -(T*Z)-(T*Z) := by
    rw [sub_mul, mul_sub, cz, anti]
    abel
  have k : V*(T*Z)=(T*Z)*V := by
    rw [← mul_assoc, comm, mul_assoc, cz, mul_assoc]
  have m : (T*Z)*T = -(T*(T*Z)) := by rw [mul_assoc,anti,mul_neg]
  rw [h]
  simp only [mul_sub, sub_mul, mul_neg, neg_mul, k, m, mul_assoc T T Z]
  abel

theorem anticommutingSquare (U V : A) (anti : U*V = -(V*U)) :
    (U+V)*(U+V) = U*U + V*V := by
  rw [add_mul,mul_add,mul_add,anti]
  abel

theorem overlap (a b r x z p : ℝ) (h : x = p*a) (k : z = p*b)
    (gap : a^2+b^2=r^2) : x^2+z^2=p^2*r^2 := by
  rw [h,k, mul_pow, mul_pow, ← mul_add, gap]

/-- A symmetric comparison with the same boundary test on both sides
    cannot orient a product. This identity is entrywise, even before norms. -/
theorem mirror [StarRing A] (B F C : A) (b : star B = B) (f : star F = F) :
    star (B*(C-F)*B) = B*(star C-F)*B := by
  rw [star_mul, star_mul, star_sub, b, f, mul_assoc]

#print axioms flip
#print axioms keep
#print axioms energyDiff
#print axioms oscillator
#print axioms anticommutingSquare
#print axioms overlap
#print axioms mirror
end ClockAlgebra
