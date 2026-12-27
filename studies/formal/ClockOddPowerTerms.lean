import Formal.ClockOddPowerTaylor

/-!
Regroup the finite expansion by moments. Even orders drop out of the imaginary part. Each odd term carries the sign from the corresponding power of i.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

def term (p f : X → ℝ) (t : ℝ) (j : ℕ) : ℂ :=
  ((OddLag.moment p f j * t^j / j.factorial : ℝ) : ℂ) * Complex.I^j

def scale (p f : X → ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * OddLag.moment p f (2*k+1) / (2*k+1).factorial

theorem terms (p f : X → ℝ) (m : ℕ) (t : ℝ) :
    polynomial p f m t = ∑ j ∈ Finset.range (m+1), term p f t j := by
  simp only [polynomial,approx,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [term,OddLag.moment,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_sum,sum_mul,sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow]
  ring

theorem even (p f : X → ℝ) (t : ℝ) (k : ℕ) : (term p f t (2*k)).im = 0 := by
  rw [term,pow_mul Complex.I,Complex.I_sq,← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_im]

theorem odd (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    (term p f t (2*k+1)).im = scale p f k * t^(2*k+1) := by
  rw [term,pow_succ Complex.I,pow_mul Complex.I,Complex.I_sq,← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← mul_assoc,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,scale]
  ring

end ClockNetwork.OddPower
