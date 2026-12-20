import Formal.ClockExchangeLimitDimension

/-!
A finite bound for the optimal contrast. Equality requires exactly the specified purity ratio, separated coherent phases and a common return after m doubled delays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}


def Grid (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  ∀ i j, ρ i j ≠ 0 → sin ((m:ℝ)*ExchangeRead.angle F s i j) = 0

theorem finite (h : State ρ) (F : Z → ℝ) (s : ℝ) (p : 0 < m)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    ExchangeRead.contrast F ρ s ≤ purity ρ * PhaseCircle.constant m := by
  have v := PhaseCircle.maximum p (admissible h F s u)
  rwa [score,total h] at v

omit [Fintype Z] in
theorem grid_iff (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    PhaseCircle.OnGrid m (mass ρ) (gap F s) ↔ Grid m F ρ s := by
  constructor
  · intro e i j l
    exact e (i,j) (pow_ne_zero 2 (norm_ne_zero_iff.mpr l))
  rintro e ⟨i,j⟩ h
  exact e i j (fun v => h (by simp [mass,v]))

theorem equality (h : State ρ) (F : Z → ℝ) (s : ℝ) (p : 0 < m)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    ExchangeRead.contrast F ρ s = purity ρ * PhaseCircle.constant m ↔
      purity ρ = (m:ℝ)*diagonalMass ρ ∧ Separated F ρ s ∧ Grid m F ρ s := by
  have e := PhaseCircle.equality p (admissible h F s u)
  rw [score,total h,grid_iff] at e
  rw [e,← no_extra,collision]
  have b := mul_le_mul_of_nonneg_left (minimum F ρ s) (Nat.cast_nonneg m)
  unfold collision at b
  constructor
  · rintro ⟨c,g⟩
    exact ⟨u.antisymm (b.trans_eq c.symm),le_antisymm (minimum F ρ s)
      (le_of_mul_le_mul_left (c.symm.le.trans u) (Nat.cast_pos.mpr p)),g⟩
  rintro ⟨c,y,g⟩
  exact ⟨c.trans (congrArg (fun x => (m:ℝ)*x) y),g⟩

theorem universal (h : State ρ) (F : Z → ℝ) (s : ℝ) :
    ExchangeRead.contrast F ρ s < 2/π * purity ρ := by
  obtain ⟨p,q⟩ := count h
  have k := (scale h).1.trans_le (scale h).2.1
  exact (finite h F s p q).trans_lt
    ((mul_lt_mul_of_pos_left (PhaseCircle.below p) k).trans_eq (mul_comm _ _))

end ClockNetwork.ExchangeLimit
