import Formal.ClockSpreadPairOptimum

/-!
Flat rank r in dimension d gives a closed expression. When r exceeds half the space the complement supplies only d-r nonzero gaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

def uniform (r : ℕ) (i : ℕ) := if i < r then (r:ℝ)⁻¹ else 0

variable {r : ℕ}

theorem sorted (h : r ≤ d) : ListOf d (uniform r) := by
  refine ⟨by simp [uniform,not_lt.mpr h],?_⟩
  intro i j p _
  unfold uniform
  split_ifs <;> first | exact le_rfl | positivity | omega

theorem total_mass (p : 0 < r) (h : r ≤ d) : ∑ i ∈ range d, uniform r i = 1 := by
  have k : (range d).filter (fun i => i<r) = range r := by
    ext i;simp only [mem_filter,mem_range];omega
  unfold uniform
  rw [← sum_filter,k,sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem gap (p : i < d/2) (r : ℕ) :
    CycleSpread.gapAt d (uniform r) i =
      if i < min r (d-r) then (r:ℝ)⁻¹ else 0 := by
  unfold CycleSpread.gapAt uniform
  split_ifs <;> first | ring1 | omega

theorem amount (d r : ℕ) :
    CycleSpread.cube d (uniform r) = (min r (d-r) : ℕ)/(r:ℝ)^3 := by
  have e : (range (d/2)).filter (fun i => i < min r (d-r)) = range (min r (d-r)) := by
    ext i;simp only [mem_filter,mem_range];omega
  rw [CycleSpread.cube]
  calc
    _ = ∑ i ∈ range (d/2), if i < min r (d-r) then ((r:ℝ)⁻¹)^3 else 0 := by
      apply sum_congr rfl
      intro i p
      rw [gap (mem_range.mp p)]
      split <;> simp
    _ = _ := by
      rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul,inv_pow,div_eq_mul_inv]

theorem flat (p : 0 < r) (h : r ≤ d) :
    IsGreatest (available d (uniform r))
      (1/2 + (min r (d-r) : ℕ)/(4*Real.sqrt 3*(r:ℝ)^3)) := by
  have e := maximum (sorted h) (total_mass p h)
  rw [limit,amount,div_div,mul_comm ((r:ℝ)^3)] at e
  exact e

end ClockNetwork.SpreadPair
