import Formal.ClockOddBendTaylor

/-!
Differentiating twice reduces the first odd order by two. Up to that reduced order both the overlap and its first derivative have real Taylor polynomials.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

def coefficient (p f : X → ℝ) (k : ℕ) := OddPower.scale (tilt (tilt p f) f) f k

theorem raised (p f : X → ℝ) (n : ℕ) :
    OddLag.moment (tilt p f) f n = OddLag.moment p f (n+1) := by
  simp only [OddLag.moment,tilt,pow_succ']
  simp only [mul_assoc]

theorem shifted (h : First p f (k+1)) : First (tilt (tilt p f) f) f k := by
  constructor
  · intro j b
    rw [raised,raised,show 2*j+1+1+1=2*(j+1)+1 by omega]
    exact h.vanish _ (by omega)
  rw [raised,raised,show 2*k+1+1+1=2*(k+1)+1 by omega]
  exact h.nonzero

theorem live (h : First p f (k+1)) : coefficient p f k ≠ 0 :=
  OddPower.live (shifted h)

theorem early (h : First p f (k+1)) (t : ℝ) :
    (OddPower.polynomial p f (2*k+1) t).im = 0 := by
  rw [OddPower.terms,Complex.im_sum]
  exact sum_eq_zero fun j r => OddPower.vanished h (by have := mem_range.mp r;omega) t

theorem term (h : First p f (k+1)) (b : j ≤ 2*k+1) (t : ℝ) :
    (OddPower.term (tilt p f) f t j).re = 0 := by
  rcases Nat.even_or_odd j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [OddPower.term,raised,← two_mul,h.vanish _ (by omega)]
    simp
  rw [OddPower.term,pow_succ Complex.I,pow_mul Complex.I,Complex.I_sq,
    ← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,← mul_assoc,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,
    sub_zero]

theorem quiet (h : First p f (k+1)) (t : ℝ) :
    (Complex.I * OddPower.polynomial (tilt p f) f (2*k+1) t).im = 0 := by
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
    OddPower.terms,Complex.re_sum]
  exact sum_eq_zero fun j r => term h (Nat.lt_succ_iff.mp (mem_range.mp r)) t

end ClockNetwork.OddBend
