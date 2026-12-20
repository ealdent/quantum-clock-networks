import Formal.ClockWindowCertRound

/-!
Bounds for rounded complex products. Repeated multiplication by the
base can use a linear error budget. Binary powering uses a small
reserve at each positive exponent to absorb product cross terms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

theorem product_error (p : ‖a-cis x‖ ≤ u) (q : ‖b-cis y‖ ≤ v)
    (h : ‖z-a*b‖ ≤ s) : ‖z-cis (x+y)‖ ≤ s + (u*v+u+v) := by
  have g := (norm_nonneg _).trans p
  have d := (norm_nonneg _).trans q
  have j : a*b - cis x * cis y =
      (a-cis x)*(b-cis y) + (a-cis x)*cis y + cis x*(b-cis y) := by ring
  have l : ‖a*b-cis (x+y)‖ ≤ u*v+u+v := by
    rw [cis_add,j]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,unit,mul_one]
      exact add_le_add (mul_le_mul p q (norm_nonneg _) g) p
    rw [norm_mul,unit,one_mul]
    exact q
  exact across h l

theorem linear_error (e : 0 ≤ ε) (p : ‖a-cis x‖ ≤ u) (m : u ≤ 1)
    (q : ‖b-cis y‖ ≤ 8*ε) (h : ‖z-a*b‖ ≤ 3/2*ε) :
    ‖z-cis (x+y)‖ ≤ u+18*ε := by
  refine (product_error p q h).trans ?_
  nlinarith

theorem binary_error (e : 0 ≤ ε) (p : ‖a-cis x‖ ≤ u-2*ε)
    (q : ‖b-cis y‖ ≤ v-2*ε) (d : 4*u*v ≤ ε) (h : ‖z-a*b‖ ≤ 3/2*ε) :
    ‖z-cis (x+y)‖ ≤ u+v-2*ε := by
  have g := (norm_nonneg _).trans p
  have j := (norm_nonneg _).trans q
  have k : (u-2*ε)*(v-2*ε) ≤ u*v :=
    mul_le_mul (by linarith) (by linarith) j (by linarith)
  linarith [product_error p q h]

end ClockNetwork.WindowCert
