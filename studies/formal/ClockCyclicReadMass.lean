import Formal.ClockBandMaximumPeriod

/-!
For a cyclic orbit of m doubled delays, the Fejér kernel at order m detects exactly the weight at a zero chord.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


theorem collapsed {a b : I → ℝ} (g : PhaseCircle.OnGrid m b a) :
    PhaseCircle.average b a m = (m:ℝ)^2*PhaseCircle.atom b a := by
  rw [PhaseCircle.atom,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · next e => rw [PhaseCircle.double,e];norm_num [PhaseCircle.peak];ring
  next e =>
    rw [mul_zero]
    by_cases h : b i = 0
    · rw [h,zero_mul]
    have t := PhaseCircle.product (a i) m
    rw [g i h,zero_pow (by decide : 2 ≠ 0)] at t
    rw [(mul_eq_zero.mp t).resolve_left (pow_ne_zero _ e),mul_zero]

theorem admissible (h : State ρ) (p : 0 < m) (g : shifted F ρ (2*m*s) = ρ) :
    PhaseCircle.Admissible m (ExchangeLimit.mass ρ) (ExchangeLimit.gap F s) := by
  have y (k : ℕ) (_ : 0 < k) (_ : k < m) := ExchangeLimit.moments h F s k
  refine ⟨fun _ => sq_nonneg _,y,?_⟩
  have v := PhaseCircle.lower y (le_refl m)
  rw [collapsed ((ExchangeLimit.grid_iff m F ρ s).mpr ((ExchangeLimit.periodic ..).mpr g)),
    sq,mul_assoc] at v
  exact le_of_mul_le_mul_left v (Nat.cast_pos.mpr p)

end ClockNetwork.CyclicRead
