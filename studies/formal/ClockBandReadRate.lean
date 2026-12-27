import Formal.ClockBandReadWindow

/-!
Sum the Born probabilities over all r² pairs of
hidden modes. The correct rate has a finite formula.
The wrong rate is zero at every origin.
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


def edge (d r : ℕ) : ℝ := ((d-2*r:ℕ):ℝ) / d
def rate (d r : ℕ) : ℝ :=
  edge d r ^ 2 * ((∑ k : Fin r, ∑ l : Fin r, gain d k l) / (r:ℝ)^2)

def outcome (d r : ℕ) (t : ℝ) (f e : Bool) :=
  Abstain.answer (reader d r) (localClock d) (band d r) t BandFilter.delay f e

theorem origin (d r : ℕ) (t : ℝ) (f e : Bool) :
    outcome d r t f e = outcome d r 0 f e :=
  BandFilter.blind d r t BandFilter.delay 0 (some f) e

theorem formula (d r : ℕ) (t : ℝ) (f e : Bool) :
    outcome d r t f e = if f=e then rate d r else 0 := by
  rw [origin,outcome,Abstain.answer,mix]
  by_cases p : f=e
  · simp only [measured,if_pos p,← mul_sum]
    rw [rate,edge,BandClock.amount]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [measured,if_neg p,mul_zero,sum_const_zero]

theorem correct (d r : ℕ) (t : ℝ) (f : Bool) : outcome d r t f f = rate d r := by
  rw [formula,if_pos rfl]

theorem certain (d r : ℕ) (t : ℝ) (f : Bool) : outcome d r t f (!f) = 0 := by
  rw [formula,if_neg (by cases f <;> decide)]

theorem interval (p : 0 < r) (h : 4*r ≤ d) : rate d r ∈ Set.Icc (0:ℝ) 1 := by
  have g := (Abstain.proper.mpr (measurement p h)).1 true
  have u := ExchangeRead.prepared (source p (by omega : r ≤ d)) (localClock d)
    0 BandFilter.delay true
  have a := Frozen.interval u.positive g
  rw [u.normalized,Complex.one_re] at a
  rw [← correct d r 0 true]
  exact a

end ClockNetwork.BandRead
