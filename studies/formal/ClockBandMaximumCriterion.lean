import Formal.ClockBandMaximumZeros

/-!
Test a proposed delay using only matched labels from different residue classes. This characterizes the best contrast for every local frequency table.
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


def Cross (m : ℕ) (F : Site d → ℝ) (s : ℝ) :=
  ∀ i j : Fin d, i.val%m ≠ j.val%m →
    sin (angle F s (i,i) (j,j)) ≠ 0 ∧ sin ((m:ℝ)*angle F s (i,i) (j,j)) = 0

theorem pattern (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    Separated F (band d r) s ∧ Grid m F (band d r) s ↔ Cross m F s := by
  constructor
  · rintro ⟨a,b⟩ i j e
    have k := live p q h e
    exact ⟨fun t => e (by rw [show i = j from congrArg Prod.fst (a (i,i) (j,j) k t)]),b _ _ k⟩
  intro g
  constructor
  · rintro ⟨i,l⟩ ⟨j,u⟩ v t
    obtain ⟨rfl,rfl⟩ : i = l ∧ j = u := BandClock.present v
    by_contra b
    have z : i ≠ j := by rintro rfl;exact b rfl
    exact (g i j (mt (zero p q h z).mpr v)).1 t
  rintro ⟨i,l⟩ ⟨j,u⟩ v
  obtain ⟨rfl,rfl⟩ : i = l ∧ j = u := BandClock.present v
  by_cases b : i = j
  · subst j;simp [angle]
  exact (g i j (mt (zero p q h b).mpr v)).2

theorem threshold (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    r ≤ d ∧ purity (band d r) = (m:ℝ) * QuadraticLadder.diagonalMass (band d r) := by
  have t : r ≤ d := h.symm ▸ Nat.le_mul_of_pos_right _ q
  refine ⟨t,?_⟩
  rw [QuadraticLadder.pure p t,QuadraticLadder.populations p t,h]
  push_cast
  field_simp

theorem optimum (p : 0 < r) (q : 0 < m) (h : d = r*m) (F : Site d → ℝ) (s : ℝ) :
    contrast F (band d r) s ≤ PhaseCircle.constant m / r ∧
    (contrast F (band d r) s = PhaseCircle.constant m / r ↔ Cross m F s) := by
  obtain ⟨t,g⟩ := threshold p q h
  have z := BandClock.source p t
  rw [show PhaseCircle.constant m/r = purity (band d r)*PhaseCircle.constant m by
    rw [QuadraticLadder.pure p t];ring]
  exact ⟨ExchangeLimit.finite z F s q g.le,(ExchangeLimit.equality z F s q g.le).trans
    ((and_iff_right g).trans (pattern p q h))⟩

end ClockNetwork.BandMaximum
