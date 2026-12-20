import Formal.ClockBandReadLimit

/-!
Even at the borderline d = 4r a matched pair of
modes has gain one. This yields a strictly positive
probability before any asymptotic estimate is used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandRead
open Readout Resonance Register Offset Apparatus Grouped

open BandFilter BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {w : Window d r} {a : Path r}


theorem diagonal (h : 4*r ≤ d) (k : Fin r) : gain d k k = 1 := by
  have g : ratio d k k = 1 := root_cancel d k.val
  rw [gain,g,filterValue]
  simp only [one_pow,mul_one,← Complex.ofReal_sum,BandFilter.normalized h,Complex.ofReal_one,
    Complex.normSq_one]

theorem minimum (p : 0 < r) (h : 4*r ≤ d) : edge d r ^ 2 / r ≤ rate d r := by
  have u : ∑ k : Fin r, ∑ l : Fin r, gain d k l ≥ (r:ℝ) := by
    have e : ∑ _ : Fin r, (1:ℝ) ≤ ∑ k : Fin r, ∑ l : Fin r, gain d k l := by
      refine sum_le_sum fun k _ => ?_
      rw [← diagonal h k]
      exact single_le_sum (f:=fun l => gain d k l)
        (fun _ _ => Complex.normSq_nonneg _) (mem_univ k)
    simpa using e
  rw [rate,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)]
  have a : (r:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  rw [sq,← mul_assoc,inv_mul_cancel₀ a,one_mul]
  exact u

theorem positive (p : 0 < r) (h : 4*r ≤ d) : 0 < rate d r := by
  have a : 0 < d-2*r := by omega
  have b : 0 < d := by omega
  apply lt_of_lt_of_le _ (minimum p h)
  unfold edge
  positivity

end ClockNetwork.BandRead
