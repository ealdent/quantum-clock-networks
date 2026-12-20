import Formal.ClockLampFilterRadius

/-!
Horner evaluation over pairs of integers with a shared
denominator. The proof identifies the result with the
usual polynomial over the complex numbers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate

def fold (c : ℕ → Gaussian) (z : Gaussian) (d : ℤ) : ℕ → ℕ → Gaussian → Gaussian
  | _,0,b => b
  | l,n+1,b => fold c z d (l+1) n (plus (times z b) (scale (d^(l+1)) (c n)))

def poly (c : ℕ → Gaussian) (z : Gaussian) (d : ℤ) (n : ℕ) :=
  fold c z d 0 n (0,0)

theorem identity (c : ℕ → Gaussian) (z : Gaussian) {d : ℤ} (h : 0 < d)
    (l n : ℕ) (b : Gaussian) :
    value (fold c z d l n b) = value b * (value z)^n +
      (d:ℂ)^(l+n) * ∑ k ∈ range n, value (c k)*(frac z d)^k := by
  induction n generalizing b l with
  | zero => simp [fold]
  | succ n ih =>
    have g : (d:ℂ)^n * (frac z d)^n = (value z)^n := by
      rw [← mul_pow,frac,mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
    rw [fold,ih,plus_val,times_val,scale_val,sum_range_succ,
      show l+(n+1) = l+1+n by omega,Int.cast_pow,pow_add, pow_succ (value z)]
    linear_combination -((d:ℂ)^(l+1)*value (c n))*g

theorem evaluate (c : ℕ → Gaussian) (z : Gaussian) {d : ℤ} (h : 0 < d)
    (n : ℕ) (D : ℤ) :
    frac (poly c z d n) (D*d^n) =
      ∑ k ∈ range n, frac (c k) D * (frac z d)^k := by
  have f : (d:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.ne')
  rw [frac,poly,identity _ _ h,show value (0,0) = 0 by simp [value],zero_mul,
    zero_add,zero_add,Int.cast_mul,Int.cast_pow,mul_comm (D:ℂ),mul_div_mul_left _ _ f]
  rw [sum_div]
  exact sum_congr rfl fun _ _ => by unfold frac;ring

end ClockNetwork.LampFilter
