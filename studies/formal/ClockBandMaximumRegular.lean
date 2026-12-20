import Formal.ClockBandMaximumCriterion

/-!
Equally spaced levels attain the optimum at delay π/m. The m one-input states spaced by twice that delay have a sharp conserving decoder.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}


def rate (r m : ℕ) := (1+PhaseCircle.constant m/r)/2

theorem regular (d : ℕ) (q : 0 < m) : Cross m (localClock d) (π/m) := by
  intro i j e
  change sin (((i.val:ℝ)-j.val)*(π/m)) ≠ 0 ∧
    sin ((m:ℝ)*(((i.val:ℝ)-j.val)*(π/m))) = 0
  refine ⟨mt (two m q _ _).mp e,?_⟩
  have k : (m:ℝ)*(((i.val:ℝ)-j.val)*(π/m)) = ((i.val:ℝ)-j.val)*π := by field_simp
  rw [k,← Int.cast_natCast i.val,← Int.cast_natCast j.val,← Int.cast_sub,sin_int_mul_pi]

theorem attains (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    contrast (localClock d) (band d r) (π/m) = PhaseCircle.constant m / r :=
  (optimum p q h _ _).2.mpr (regular d q)

theorem ceiling (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    ExchangeLimit.ceiling (band d r) m = rate r m := by
  rw [ExchangeLimit.ceiling,QuadraticLadder.pure p (threshold p q h).1,rate]
  ring

theorem calibrated (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    TickLimit.Calibrated (BandClock.total d)
      (TickLimit.list m (localClock d) (band d r) (π/m)) := by
  obtain ⟨a,b⟩ := threshold p q h
  apply (TickLimit.clock (BandClock.source p a) (BandClock.stationary d r)
    (localClock d) (π/m) q b.le).2.mp
  rw [attains p q h,QuadraticLadder.pure p a]
  ring

theorem count (p : 0 < r) (q : 0 < m) (h : d = r*m)
    (z : I → Site d → ℂ) (g : ∀ i, UnitPhases (z i)) {M : I → Operator (Site d)}
    (u : TickLimit.Reads M (fun i => rotate (z i) (band d r))) :
    Fintype.card I ≤ m := by
  by_cases w : Fintype.card I = 0
  · exact w.le.trans (Nat.zero_le _)
  obtain ⟨a,b⟩ := threshold p q h
  have c := BandClock.source p a
  have t := TickLimit.arbitrary (Nat.pos_of_ne_zero w) c z g u
  rw [b] at t
  exact_mod_cast le_of_mul_le_mul_right t (ExchangeLimit.scale c).1

end ClockNetwork.BandMaximum
