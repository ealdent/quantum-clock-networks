import Formal.ClockAbstainEntries

/-!
A single ordered pair reduces to one scalar inequality.
A zero-probability wrong answer forces either an inactive
detector or a rank-one occupied block. On an active block
it also fixes the phase of the detector entry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open Real
open scoped ComplexConjugate
variable {a r d e b : ℝ} {z w u : ℂ}

def reading (a r d : ℝ) (z u : ℂ) := a*d + r*(z*u).re

theorem nonnegative (p : 0 ≤ r) (g : r ≤ a) (h : ‖z‖ ≤ d) (q : ‖u‖ = 1) :
    (a-r)*d ≤ reading a r d z u ∧ 0 ≤ reading a r d z u := by
  have v : -(z*u).re ≤ d := by
    rw [← Complex.neg_re]
    exact (Complex.re_le_norm _).trans (by rw [norm_neg,norm_mul,q,mul_one];exact h)
  have b : (a-r)*d ≤ reading a r d z u := by
    unfold reading
    nlinarith only [mul_le_mul_of_nonneg_left v p]
  exact ⟨b,le_trans (mul_nonneg (sub_nonneg.mpr g) ((norm_nonneg z).trans h)) b⟩

theorem full_rank (p : 0 ≤ r) (g : r < a) (h : ‖z‖ ≤ d) (q : ‖u‖ = 1)
    (l : reading a r d z u = 0) : d = 0 ∧ z = 0 := by
  have b := (nonnegative p g.le h q).1
  rw [l] at b
  have m : d ≤ 0 := nonpos_of_mul_nonpos_right b (sub_pos.mpr g)
  have x := norm_eq_zero.mp (le_antisymm (h.trans m) (norm_nonneg z))
  exact ⟨le_antisymm m ((norm_nonneg z).trans h),x⟩

theorem align (p : 0 < a) (h : ‖z‖ ≤ d) (q : ‖u‖ = 1)
    (l : reading a a d z u = 0) : z = -(d:ℂ) * conj u := by
  have b : d + (z*u).re = 0 := by
    apply (mul_eq_zero.mp _).resolve_left p.ne'
    rwa [mul_add]
  have g : ‖z*u‖ ≤ d := by rwa [norm_mul,q,mul_one]
  have t : (z*u).im = 0 := by
    have e := pow_le_pow_left₀ (norm_nonneg _) g 2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at e
    rw [show (z*u).re = -d by linarith] at e
    nlinarith
  have v : z*u = -(d:ℂ) := by
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero] <;> linarith
  rw [← v,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,q,one_pow,
    Complex.ofReal_one,mul_one]

theorem right (a d : ℝ) (q : ‖u‖ = 1) :
    reading a a d (-(d:ℂ)*u) u = 2*a*d*(1-u.re^2) := by
  have e : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,q,one_pow]
  simp only [reading,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_im,
    Complex.neg_im,Complex.ofReal_im]
  linear_combination a*d*e

theorem wrong (a d : ℝ) (q : ‖u‖ = 1) :
    reading a a d (-(d:ℂ)*u) (conj u) = 0 := by
  rw [reading,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,q,one_pow,
    Complex.ofReal_one,mul_one,Complex.neg_re,Complex.ofReal_re]
  ring

end ClockNetwork.Abstain
