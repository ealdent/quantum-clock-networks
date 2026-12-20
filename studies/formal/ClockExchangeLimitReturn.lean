import Formal.ClockExchangeLimitLottery

/-!
A phase grid on the nonzero matrix entries is exactly a return of the density matrix after m doubled delays.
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


theorem spin_iff (x : ℝ) : spin (2*x) = 1 ↔ sin x = 0 := by
  constructor
  · intro g
    have l := (ToneRead.components (2*x)).1
    rw [g,Complex.one_re,PhaseCircle.double] at l
    nlinarith
  intro h
  apply Complex.ext
  · rw [(ToneRead.components _).1,PhaseCircle.double,h];norm_num
  rw [(ToneRead.components _).2,sin_two_mul,h];simp

omit [Fintype Z] in
theorem step (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (k : ℕ) (i j : Z) :
    ExchangeRead.shifted F ρ (2*k*s) i j =
      spin (2*((k:ℝ)*ExchangeRead.angle F s i j)) * ρ i j := by
  rw [ExchangeRead.entry,ExchangeRead.angle,ExchangeRead.angle]
  congr 2
  ring

omit [Fintype Z] in
theorem periodic (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    Grid m F ρ s ↔ ExchangeRead.shifted F ρ (2*m*s) = ρ := by
  constructor
  · intro h
    ext i j : 1
    rw [step]
    by_cases g : ρ i j = 0
    · rw [g,mul_zero]
    rw [(spin_iff _).mpr (h i j g),one_mul]
  intro e i j g
  have t := step F ρ s m i j
  rw [e] at t
  exact (spin_iff _).mp (mul_right_cancel₀ g (t.symm.trans (one_mul _).symm))

theorem chord (h : State ρ) (F : Z → ℝ) (s : ℝ) (p : 0 < m)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    ExchangeRead.contrast F ρ s = purity ρ * PhaseCircle.constant m ↔
      ∀ k : ℕ, 0 < k → k < m → (ExchangeRead.shifted F ρ (2*k*s) * ρ).trace.re = 0 := by
  have g := admissible h F s u
  have a : 0 ≤ purity ρ := (scale h).1.le.trans (scale h).2.1
  constructor
  · intro l
    obtain ⟨e,v⟩ := (PhaseCircle.equality p g).mp (by rwa [score,total h])
    intro k i j
    rw [← overlap h]
    exact (PhaseCircle.recover p g (PhaseCircle.grid_mean e v)).cancels k i j
  intro c
  have z : PhaseCircle.Rule m (mass ρ) (gap F s) :=
    ⟨g.weights,fun k i j => (overlap h F s k).trans (c k i j)⟩
  have b := PhaseCircle.bound p (PhaseCircle.admissible p a) z
    ((PhaseCircle.total p _).trans (total h).symm)
  rw [PhaseCircle.polygon p,score] at b
  exact le_antisymm (finite h F s p u) b

end ClockNetwork.ExchangeLimit
