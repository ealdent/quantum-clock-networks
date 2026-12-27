import Formal.ClockToneReadComponents

/-!
Integer powers cancel the common unknown origin. The
one surviving comparison needs the sign of a real number.
No search for an origin and no phase unwrapping are used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}

def product (p q : ℕ) (w : Index → ℝ) :=
  vector w true ^ q * conj (vector w false ^ p)

def answer (p q : ℕ) (β : ℝ) (w : Index → ℝ) :=
  decide (0 < sin (q*β)*(product p q w).im)

theorem residual (b : 0 < p) (d : 0 < q)
    {u v : ℝ} (l : |u| < radius p q β) (g : |v| < radius p q β) :
    |q*u - p*v| < angle (q*β) := by
  apply (abs_sub _ _).trans_lt
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  apply (add_lt_add (mul_lt_mul_of_pos_left l (by positivity : 0 < (q:ℝ)))
    (mul_lt_mul_of_pos_left g (by positivity : 0 < (p:ℝ)))).trans_eq
  rw [← add_mul,add_comm (q:ℝ),DualTone.radius,mul_div_cancel₀ _ (by positivity)]

theorem combine {x₀ x₁ c₀ c₁ : ℝ}
    (l : vector w true = (c₁:ℂ)*spin x₁)
    (g : vector w false = (c₀:ℂ)*spin x₀) :
    (product p q w).im = c₁^q*c₀^p * sin (q*x₁ - p*x₀) := by
  rw [product,l,g,mul_pow,mul_pow,power,power,map_mul,map_pow,Complex.conj_ofReal,
    conj_spin,mul_mul_mul_comm,← add,← sub_eq_add_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,add_zero,(components _).2]

theorem centered (d : 0 < q) (p : ℕ) (β t u v : ℝ) (f : Bool) :
    q*(signed f (DualTone.phase ((p:ℝ)/q) β true t)+u) -
    p*(signed f (DualTone.phase ((p:ℝ)/q) β false t)+v) =
      signed f (q*β) + (q*u-p*v) := by
  cases f <;> simp [signed,DualTone.phase,DualTone.speed] <;> field_simp <;> ring

end ClockNetwork.ToneRead
