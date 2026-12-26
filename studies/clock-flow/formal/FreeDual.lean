import ClockFlow.HalfLaw

/-! Squared edge coefficients. Replacing the final second coefficient
by cap aggregates the whole tail without changing any earlier data. -/
noncomputable section
namespace ClockFlow.HalfLine
open Prediction Real Finset Filter Topology Sustained
variable {a q : ℝ}

def factor : ℕ → ℝ
  | 0 => 1
  | _+1 => 1/2

def left (a q : ℝ) : ℕ → ℝ
  | 0 => (1-a)*(1-q^2)/(2*q)
  | j+1 => q*den a q j/(2*den a q (j+1))

def right (a q : ℝ) (n : ℕ) := factor n * den a q (n+1)/(q*den a q n)
def cap (a q : ℝ) (n : ℕ) := right a q n - q*factor n

theorem factor_pos (n : ℕ) : 0 < factor n := by cases n <;> norm_num [factor]

namespace Rates
variable (h : Rates a q)
include h

theorem left_pos (n : ℕ) : 0 < HalfLine.left a q n := by
  cases n with
  | zero => exact div_pos (mul_pos (sub_pos.mpr h.right) h.sep) (mul_pos two_pos h.pos)
  | succ n => exact div_pos (mul_pos h.pos (h.positive n)) (mul_pos two_pos (h.positive _))

theorem right_pos (n : ℕ) : 0 < HalfLine.right a q n :=
  div_pos (mul_pos (factor_pos n) (h.positive _)) (mul_pos h.pos (h.positive _))

theorem last (n : ℕ) : cap a q n = factor n*a*(1-q^2)/(q*den a q n) := by
  have u := h.positive n
  have p := h.pos
  rw [cap,HalfLine.right,step]
  field_simp
  ring

theorem cap_pos (n : ℕ) : 0 < cap a q n := by
  rw [h.last]
  exact div_pos (mul_pos (mul_pos (factor_pos n) h.left) h.sep) (mul_pos h.pos (h.positive _))

theorem diagonal (n : ℕ) : HalfLine.left a q n + HalfLine.right a q n = pole q := by
  have p := h.pos
  cases n with
  | zero =>
    rw [HalfLine.left,HalfLine.right,factor,step,first,pole]
    field_simp
    ring
  | succ n =>
    have u := h.positive (n+1)
    rw [HalfLine.left,HalfLine.right,factor,step (n+1),pole]
    field_simp
    rw [step n]
    ring

theorem off (n : ℕ) : HalfLine.right a q n * HalfLine.left a q (n+1) = factor n/2 := by
  have p := h.pos
  have u := h.positive n
  have v := h.positive (n+1)
  rw [HalfLine.left,HalfLine.right]
  field_simp

theorem flux (n : ℕ) :
    HalfLine.left a q n * mass a q n = HalfLine.right a q n * mass a q (n+1) := by
  have p := h.pos
  cases n with
  | zero =>
    have u := h.positive 1
    rw [HalfLine.left,HalfLine.right,factor,mass,mass,first,pow_zero]
    field_simp
  | succ n =>
    have u := h.positive n
    have v := h.positive (n+1)
    have w := h.positive (n+1+1)
    rw [HalfLine.left,HalfLine.right,factor,mass,mass,pow_succ q n]
    field_simp

theorem end_flux (n : ℕ) :
    HalfLine.left a q n * mass a q n = cap a q n * tail a q n := by
  have p := h.pos
  have u := h.positive n
  have v := h.positive (n+1)
  rw [h.flux,h.last,HalfLine.right,mass]
  change _ = _ * (2*(1-a)*(q^n)^2/den a q n)
  field_simp

end Rates
end ClockFlow.HalfLine
