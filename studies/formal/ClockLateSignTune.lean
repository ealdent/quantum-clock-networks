import Formal.ClockLateSignThreshold

/-!
Optimize the signal in the three chosen ports over the splitter parameters. The proof uses Bernoulli's inequality and a factorization of the tangent error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def stay (d : ℕ) := Real.sqrt ((d:ℝ)/(d+2))
def leak (d : ℕ) := Real.sqrt (2/((d:ℝ)+2))
def peak (d : ℕ) := leak d ^ 2 * stay d ^ d

theorem tuning {d : ℕ} (p : 0 < d) : 0 < stay d ∧ 0 < leak d ∧
    stay d ^ 2 + leak d ^ 2 = 1 ∧ (d:ℝ) * leak d ^ 2 = 2 * stay d ^ 2 := by
  unfold stay leak
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [← add_div,div_self (by positivity)]
  · ring

theorem bound {d : ℕ} (p : 0 < d) (x : ℝ) (w : 0 ≤ x) :
    (1-x^2) * x^d ≤ peak d := by
  obtain ⟨u,v,h,k⟩ := tuning p
  unfold peak
  rcases w.eq_or_lt with rfl|a
  · rw [zero_pow p.ne',mul_zero]
    positivity
  have j : 1-x^2 ≤ leak d ^ 2 * (1 + d * (stay d / x - 1)) := by
    field_simp
    have e : 0 ≤ (x-stay d)^2 * (x+2*stay d) := by positivity
    linear_combination e - x * h + (x-stay d) * k
  calc
    _ ≤ leak d ^ 2 * (1 + d * (stay d / x - 1)) * x^d :=
      mul_le_mul_of_nonneg_right j (by positivity)
    _ ≤ leak d ^ 2 * (1 + (stay d / x - 1))^d * x^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (one_add_mul_le_pow (by linarith [show 0 < stay d / x by positivity]) d)
        (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [add_sub_cancel, mul_assoc,← mul_pow,div_mul_cancel₀ _ a.ne']

end ClockNetwork.LateSign
