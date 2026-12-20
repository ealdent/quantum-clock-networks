import Formal.ClockWindowCertTree

/-!
A unit complex phase is 1-Lipschitz in its real argument.
The complex Taylor bound comes from the exponential series, with
a factor of two reserved for the whole remaining tail.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

def cis (x : ℝ) := Complex.exp (x * Complex.I)

theorem unit (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem chord (u : ℝ) : ‖cis u - cis (-u)‖ ≤ 2*|u| := by
  have k : cis u - cis (-u) = 2 * (Real.sin u:ℂ) * Complex.I := by
    simp only [cis,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [k,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)

theorem phase_error (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  let m := (x+y)/2
  let v := (x-y)/2
  have j : cis x - cis y = cis m * (cis v - cis (-v)) := by
    rw [mul_sub,← cis_add,← cis_add,show m+v=x by unfold v m; ring,
      show m+ -v=y by unfold v m; ring]
  rw [j,norm_mul,unit,one_mul]
  refine (chord v).trans ?_
  rw [show v=(x-y)/2 by rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

def expansion (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, ((x:ℂ)*Complex.I)^k / k.factorial

theorem tail (n : ℕ) (h : |x| ≤ s) (b : 2*s ≤ n+1) :
    ‖cis x - expansion n x‖ ≤ 2*s^n/n.factorial := by
  have a : ‖(x:ℂ)*Complex.I‖ ≤ s := by simpa using h
  have d : ‖(x:ℂ)*Complex.I‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  refine (Complex.exp_bound' d).trans ?_
  rw [show 2*s^n/(n.factorial:ℝ)=s^n/n.factorial*2 by ring]
  gcongr

end ClockNetwork.WindowCert
