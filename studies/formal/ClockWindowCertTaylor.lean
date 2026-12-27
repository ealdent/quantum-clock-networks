import Formal.ClockWindowCertCoefficient

/-!
On a cell with coordinate v between zero and one, the exact
shifted complex expansion becomes a real cosine polynomial.
The discarded terms have a single bound uniform over the cell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

def series (t x : ℝ) (k : ℕ) := signedPart (cis t) k * coeff k x

theorem identity (n : ℕ) (t x v : ℝ) :
    eval n (series t x) v = (cis t * expansion (n+1) (x*v)).re := by
  rw [eval,expansion,mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  have g : cis t * (((↑(x*v):ℂ) * Complex.I)^k/k.factorial) =
      cis t * Complex.I^k * (↑(coeff k x * v^k):ℂ) := by
    unfold coeff
    push_cast
    rw [mul_pow,mul_pow]
    ring
  rw [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,series,signedPart]
  ring

def remainder (n : ℕ) : ℝ := 2*4^(n+1)/(n+1).factorial

theorem taylor (n : ℕ) (d : 6 ≤ n) (t : ℝ) (p : |x| ≤ 4) (b : v ∈ Set.Icc 0 1) :
    |Real.cos (t+x*v) - eval n (series t x) v| ≤ remainder n := by
  have q : |x*v| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg b.1]
    exact (mul_le_mul p b.2 b.1 (by norm_num)).trans (by norm_num)
  have a := tail (n+1) q (by push_cast; exact_mod_cast (show 2*4 ≤ n+1+1 by omega))
  have j := Complex.abs_re_le_norm (cis (t+x*v) - cis t * expansion (n+1) (x*v))
  rw [Complex.sub_re,← identity,show (cis (t+x*v)).re = Real.cos (t+x*v) from
    Complex.exp_ofReal_mul_I_re _] at j
  refine j.trans ?_
  rw [cis_add,← mul_sub,norm_mul,unit,one_mul]
  exact a

end ClockNetwork.WindowCert
