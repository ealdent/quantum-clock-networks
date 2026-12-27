import Formal.ClockGridLawLabels
import Formal.ClockGridLawPropagation

/-!
The k-th moment of the rotated samples is the k-th harmonic times a linear phase. A positive real part certifies that phase propagation never divides by zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

def spectrum (p f : X → ℝ) (t : ℝ) (k : ℕ) := OddLag.wave p f (k*t)
def profile (p f : X → ℝ) (t : ℝ) (k : ℕ) := cycle (spectrum p f t) k

theorem point (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    profile p f t k = OddPower.triangle p f 1 k t := by
  simp only [profile,cycle,spectrum,Nat.cast_one,Nat.cast_add,OddPower.triangle,add_comm]

theorem moments (p f : X → ℝ) (t : ℝ) (u : ℂ) (k : ℕ) :
    moment (weights p) (node f t u) k = u ^ k * spectrum p f t k := by
  simp only [moment,weights,node,mul_pow,ToneRead.power,spectrum,OddLag.wave,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_left_comm (k:ℝ)]

theorem positive (s : ∑ i, p i = 1) (r : ∀ i, 0 ≤ p i) (h : Near f t) :
    0 < (OddLag.wave p f t).re := by
  have a (i : X) : 0 < (spin (f i * t)).re :=
    by rw [(ToneRead.components _).1]; exact Real.cos_pos_of_mem_Ioo (abs_lt.mp (h i))
  simp only [OddLag.wave,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  obtain ⟨i,b,j⟩ := exists_ne_zero_of_sum_ne_zero (s.trans_ne one_ne_zero)
  exact sum_pos' (fun k _ => mul_nonneg (r k) (a k).le) ⟨i,b,mul_pos ((r i).lt_of_ne j.symm) (a i)⟩

def Short (f : X → ℝ) (t : ℝ) (n : ℕ) := ∀ j ≤ n, Near f (j*t)

theorem alive (s : ∑ i, p i = 1) (r : ∀ i, 0 ≤ p i) (h : Short f t n) :
    ∀ j ≤ n, spectrum p f t j ≠ 0 := by
  intro j b w
  have g := positive s r (h j b)
  change 0 < (spectrum p f t j).re at g
  rw [w,Complex.zero_re] at g
  exact lt_irrefl _ g

omit [Fintype X] in
theorem near (b : 0 < n) (h : Short f t n) : Near f t := by
  simpa using h 1 b

end ClockNetwork.GridLaw
