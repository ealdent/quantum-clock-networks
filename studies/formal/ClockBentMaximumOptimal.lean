import Formal.ClockBentMaximumCompact

/-!
A best delay exists. Whenever the ladder has at least two labels per residue and at least three residue classes it must lose strictly against the regular band.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


def optimal (d r D : ℕ) := sSup (Set.range (guarantee d r D))

theorem best (d r : ℕ) (u : 0 < D) :
    ∃ s, guarantee d r D s = optimal d r D :=
  (compact d r u).sSup_mem (Set.range_nonempty _)

theorem upper (d r : ℕ) (u : 0 < D) (s : ℝ) :
    guarantee d r D s ≤ optimal d r D :=
  le_csSup (compact d r u).bddAbove (Set.mem_range_self s)

theorem strict (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) :
    optimal d r D < BandMaximum.rate r m := by
  have w : 2*m ≤ d := h.symm ▸ Nat.mul_le_mul_right m p
  obtain ⟨s,e⟩ := best d r u
  obtain ⟨a,b⟩ := BandMaximum.comparison (by omega : 0 < r) (by omega : 0 < m) h D s
  rw [← e]
  exact lt_of_le_of_ne a (mt b.mp (obstruction q (by omega : 1 ≤ D+d-1) w
    (parabola u (by omega) s)))

theorem attain (u : 2*QuadraticLadder.radius d < D) (p : 0 < r) (q : r ≤ d) :
    ∃ s, ∃ T : Operator (Site d × Site d),
      Effect T ∧ Epoch.Admissible (QuadraticLadder.H d D) (Freq d D) T ∧
      ∀ t f, ExchangeRead.win T (Freq d D) (band d r) t s f = optimal d r D := by
  obtain ⟨s,e⟩ := best d r (show 0 < D by omega)
  rw [← e]
  exact ⟨s,_,(QuadraticLadder.window u p q s 0).1⟩

end ClockNetwork.BentMaximum
