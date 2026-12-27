import Formal.ClockSumCapacityClock

/-!
Extract an explicit lower bound on grid bits for ladders with at least r squared levels. The examples require increasingly fine precision even at fixed calibration tolerance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem length_bound (p : 0 < r) (q : 0 < d) (b : 0 < D)
    (h : d ^ r ≤ r ^ r * (r*(D*(d-1))+1)) : d ^ r ≤ r^(r+1)*d*D := by
  have v : 1 ≤ r * D := Nat.mul_pos p b
  calc
    _ ≤ r ^ r * (r*(D*(d-1))+r*D) := h.trans (by gcongr)
    _ = r ^ r * (r * D * (d-1+1)) := by ring
    _ = r^(r+1)*d*D := by rw [Nat.sub_add_cancel q,pow_succ];ring

theorem square (p : 3 ≤ r) (u : r^2 ≤ d) (b : 0 < D)
    (h : d ^ r ≤ r ^ r * (r*(D*(d-1))+1)) : d ^ (r-3) ≤ D^2 := by
  have q : 0 < d := lt_of_lt_of_le (by positivity) u
  have a := length_bound (by omega) q b h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^(r+3) by positivity)
  calc
    d^(r+3)*d^(r-3) = (d^r)^2 := by rw [← pow_add,← pow_mul];congr 1;omega
    _ ≤ (r^(r+1)*d*D)^2 := by gcongr
    _ = (r^2)^(r+1)*d^2*D^2 := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul r 2,mul_comm (r+1)]
    _ ≤ d^(r+1)*d^2*D^2 := by gcongr
    _ = d^(r+3)*D^2 := by rw [← pow_add]

theorem bits (p : 3 ≤ r) (q : r < d) (u : r^2 ≤ d) (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band d r) (r+1)) :
    d^(r-3) ≤ D^2 :=
  square p u b (cost (by omega) q a b g z)

theorem example48 {A B : Fin 48 → ℝ} (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band 48 3) 4) : 30 ≤ D := by
  have e := cost (by decide : 0 < 3) (by decide) a b g z
  norm_num at e
  omega

end ClockNetwork.SumCapacity
