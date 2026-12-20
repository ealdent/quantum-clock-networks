import Formal.ClockBandFilterArc

/-!
Take the distribution of a sum of r ternary variables.
These weights are used coherently in an amplitude, not
as a random choice of which relative shift to read.
The generating function factors exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


abbrev Path (r : ℕ) := Fin r → Fin 3
def offset (a : Path r) := ∑ k, (a k).val
def coeff (d : ℕ) (a : Path r) := ∏ k, tri (key d k) (a k)
def filterValue (d r : ℕ) (z : ℂ) := ∑ a : Path r, (coeff d a : ℂ) * z ^ offset a

theorem support (a : Path r) : offset a ≤ 2*r := by
  have b : ∑ k, (a k).val ≤ ∑ _ : Fin r, 2 := sum_le_sum fun k _ => by omega
  simpa [offset,mul_comm] using b

theorem positive (h : 4*r ≤ d) (a : Path r) : 0 ≤ coeff d a :=
  prod_nonneg fun k _ => nn (key_nn h k) _

theorem normalized (h : 4*r ≤ d) : ∑ a : Path r, coeff d a = 1 := by
  unfold coeff
  rw [← Fintype.prod_sum (κ:=fun _ : Fin r => Fin 3) (fun i j => tri (key d i) j)]
  exact prod_eq_one fun k _ => total (key_nn h k)

theorem split (d r : ℕ) (z : ℂ) :
    filterValue d r z = ∏ k : Fin r, response (key d k) z := by
  simp only [response,Fintype.prod_sum,filterValue,coeff,offset,Complex.ofReal_prod,
    prod_mul_distrib,prod_pow_eq_pow_sum]

theorem rejects (d : ℕ) (m l : Fin r) :
    filterValue d r (-ratio d m l) = 0 := by
  obtain ⟨k,p⟩ := index d m l
  rw [split]
  exact prod_eq_zero (mem_univ k) (by rw [← p,kill (unit d m l)])

theorem balanced (d : ℕ) (p : 0 < r) :
    ∑ a : Path r, (coeff d a : ℂ) * (-1:ℂ) ^ offset a = 0 := by
  let m : Fin r := ⟨0,p⟩
  have h := rejects d m m
  rw [ratio,root_cancel] at h
  exact h

end ClockNetwork.BandFilter
