import HJWaveGrowth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The phase times its polynomial amplitude as an actual function

A constant phase fixes the leading value at the background to one.
The derivative of the multiplier is retained. At positive orders
the amplitude and its first variations vanish at the background.
Only the second variation of the amplitude survives.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

def factor (c : ℝ) (z : Q) : ℂ :=
  Complex.exp (Complex.I * (c:ℂ) * ((volume.val z:ℂ) - (volume.val background:ℂ)))

def state (c : ℝ) (n : ℕ) (z : Q) : ℂ := factor c z * (amplitude c n).val z

variable (c : ℝ)

theorem factor_one : factor c background = 1 := by
  rw [factor, sub_self, mul_zero, Complex.exp_zero]

theorem factor_ne (z : Q) : factor c z ≠ 0 := Complex.exp_ne_zero _

theorem state_zero (z : Q) : state c 0 z = factor c z := by
  rw [state, amplitude_zero, seed_apply, mul_one]

def factorD (w : Fields J) (z : Q) : ℂ :=
  factor c z * (Complex.I * (c:ℂ) * (region.calculus.pair (momentumAt z volume) w : ℂ))

theorem factor_deriv (w : Fields J) (z : Q) :
    HasDerivAt (fun t => factor c (line z w t)) (factorD c w z) 0 := by
  have h := (((momentumAt_deriv z volume w).ofReal_comp.sub_const
    (volume.val background:ℂ)).const_mul (Complex.I * (c:ℂ))).cexp
  simpa only [factor, factorD, line, region.calculus.start] using h

theorem factorD_diff (v w : Fields J) :
    DifferentiableAt ℝ (fun t => factorD c w (line background v t)) 0 :=
  (factor_deriv c v _).differentiableAt.mul
    (((hessianAt_deriv background volume v w).ofReal_comp.const_mul
      (Complex.I * (c:ℂ))).differentiableAt)

theorem factor_jet {p : Q → ℂ} {v w : Fields J} {h : ℂ} (hp : Jet p v w 0 h) :
    Jet (fun z => factor c z * p z) v w 0 h := by
  refine Jet.mkOf (fun z => factorD c w z * p z + factor c z * firstAt p w z)
    (by rw [hp.value, mul_zero]) ?_ ?_ ?_ ?_
  · intro z
    simpa only [line_zero] using (factor_deriv c w z).mul (hp.first z)
  · simp only [hp.value, hp.critical, mul_zero, zero_add]
  · simpa only [line_zero, hp.value, mul_zero, add_zero] using
      (factor_deriv c v background).mul hp.along
  · have d := (factorD_diff c v w).hasDerivAt
    simpa only [line_zero, hp.value, hp.critical, factor_one, mul_zero, zero_add, add_zero,
      one_mul] using (d.mul hp.along).add ((factor_deriv c v background).mul hp.second)

#print axioms factor_ne
#print axioms state_zero
#print axioms factor_deriv
#print axioms factor_jet
end ADM.Quantum.HJ
